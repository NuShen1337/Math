module

public import Statement.ScalarBounds
public import Paper.KeySupport
public import Paper.CCAUniform

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA

theorem encrypt_response (pk : PublicKey) (s : Word bits) (t : EncryptionTape) :
    encrypt pk s t = gridCipher (response pk (mask t.1) (fun j => errorValue (t.2.1 j)) + offset s) t.2.2 := by
  funext j
  apply congrArg (fun a => roundGrid a (t.2.2 j))
  let v : ℤ := linear pk (mask t.1) j + errorValue (t.2.1 j) + shift s j
  change (v % q).toNat = (((((linear pk (mask t.1) j : ℤ) + errorValue (t.2.1 j) : ℤ) : ZMod q) +
    ((shift s j : Nat) : ZMod q))).val
  rw [← Int.cast_natCast (shift s j), ← Int.cast_add]
  exact (congrArg Int.toNat (ZMod.val_intCast (n := q) v)).symm

theorem response_cast (pk : PublicKey) (r : Mask) (e : Row → ℤ) : response pk r e =
    fun i => (linear pk r i : ZMod q) + (e i : ZMod q) := by
  funext i; simp only [response, Int.cast_add, Int.cast_natCast]

theorem keygen_legal (w : KeyTape) : LegalKey (keygen w).1 (keygen w).2 := by
  unfold LegalKey keygen
  dsimp only
  constructor
  · intro j; unfold sampleColumn; apply Paper.clipped_legal
  · intro i j
    have reduce (a : ℤ) : (((a % q).toNat % q : Nat) : ZMod q) = a := by
      rw [← ZMod.val_intCast, Int.toNat_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      exact ZMod.natCast_zmod_val _
    rw [reduce]
    push_cast
    rfl

private theorem projection_linear (pk : PublicKey) (x : Secret) (legal : LegalKey pk x)
    (r : Mask) (j : Fin bits) :
    projection (x j) j (fun i => (linear pk r i : ℤ)) ≡ 0 [ZMOD (q : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
  have splitC (k : Fin m) (i : Fin n) : entry pk ⟨k.val, by have := k.isLt; omega⟩ i = (pk.1 i k).val := by
    simp only [entry, dite_eq_left k.isLt]
  have splitV (i : Fin n) : entry pk ⟨m+j.val, by have := j.isLt; omega⟩ i = (pk.2 i j).val := by
    simp [entry]
  simp only [projection, linear, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Nat.cast_sum, Nat.cast_mul, splitV, splitC, legal.2, Finset.sum_mul, Finset.mul_sum, Int.cast_zero]
  rw [sub_eq_zero, Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

private abbrev period : ℤ := grid*q
abbrev center : ℤ := grid*((q-1)/2 : Nat)

private theorem grid_congr (a : Nat) (u : Word 1094) :
    (q : ℤ)*(roundGrid a u).toNat ≡ (grid : ℤ)*a + quantError a u [ZMOD period] := by
  simp only [roundGrid, quantError, BitVec.toNat_ofNat, Int.ModEq]
  split <;> push_cast <;> simp only [period, grid, q, Nat.cast_ofNat, Int.reduceMul] <;> omega

private def distance (v : ℤ) := min (v % period) ((-v) % period)

private theorem nearest_center (b : Bool) (v e : ℤ)
    (h : v ≡ (if b then center else 0) + e [ZMOD period]) (small : 2*|e| < center) :
    decide (distance (v-center) < distance v) = b := by
  have hv := h.eq
  have hn := h.neg.eq
  have hw := (h.sub_right center).eq
  have hz := (h.sub_right center).neg.eq
  cases b <;> simp [distance, center, period, Int.ModEq] at * <;>
    rcases le_total 0 e with he | he <;> simp_all [abs_of_nonneg, abs_of_nonpos] <;> omega

private theorem project_congr {L : Nat} (x : Fin m → ℤ) (j : Fin bits) (f g : Row → ℤ)
    (h : ∀ i, f i ≡ g i [ZMOD (L : ℤ)]) : projection x j f ≡ projection x j g [ZMOD (L : ℤ)] := by
  have eq (i) := (ZMod.intCast_eq_intCast_iff _ _ L).mpr (h i)
  apply (ZMod.intCast_eq_intCast_iff _ _ L).mp
  simp only [projection, Int.cast_sub, Int.cast_sum, Int.cast_mul, eq]

private theorem project_add (x : Fin m → ℤ) (j : Fin bits) (f g : Row → ℤ) :
    projection x j (fun i => f i + g i) = projection x j f + projection x j g := by
  simp only [projection, mul_add, Finset.sum_add_distrib]; ring

private theorem project_scale (x : Fin m → ℤ) (j : Fin bits) (a : ℤ) (f : Row → ℤ) :
    projection x j (fun i => a*f i) = a * projection x j f := by
  simp only [projection, mul_sub, Finset.mul_sum, mul_left_comm]

def gridResidual (pk : PublicKey) (x : Secret) (s : Word bits) (r : Mask)
    (e : Row → ℤ) (u : GridTape) (j : Fin bits) :=
  let y := response pk r e + offset s
  projection (x j) j fun i => grid*e i + quantError (y i).val (u i)

private theorem grid_at_center (pk : PublicKey) (x : Secret) (ok : LegalKey pk x)
    (s : Word bits) (r : Mask) (e : Row → ℤ) (u : GridTape) (j : Fin bits) :
    let v := projection (x j) j fun i => (((gridCipher (response pk r e + offset s) u) i).toNat : ℤ)
    (q : ℤ)*(v % grid) ≡ (if s.getLsbD j then center else 0) + gridResidual pk x s r e u j [ZMOD period] := by
  let l := fun i => (linear pk r i : ℤ)
  let y := response pk r e + offset s
  have pre (i) : ((y i).val : ℤ) ≡ l i + e i + shift s i [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, y, Pi.add_apply, response, offset, l]
  have coord (i) : (q : ℤ)*(gridCipher y u i).toNat ≡ grid*l i +
      (grid*(shift s i : ℤ) + (grid*e i + quantError (y i).val (u i))) [ZMOD period] := by
    have h := (grid_congr (y i).val (u i)).trans
      (((pre i).mul_left' (c := (grid : ℤ))).add_right (quantError (y i).val (u i)))
    change (q : ℤ)*(roundGrid (y i).val (u i)).toNat ≡ _ [ZMOD period]
    convert h using 1; ring
  have h := project_congr (L := grid*q) (x j) j _ _ coord
  rw [project_scale, project_add, project_add, project_scale, project_scale] at h
  have sh : projection (x j) j (fun i => (shift s i : ℤ)) =
      if s.getLsbD j then (((q-1)/2 : Nat) : ℤ) else (0 : ℤ) := by
    have zero (k : Fin m) : shift s ⟨k.val, by have := k.isLt; omega⟩ = 0 := by
      simp [shift, Nat.not_le_of_lt k.isLt]
    simp only [projection, zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [shift, Nat.le_add_right, Nat.add_sub_cancel_left, true_and]
    split <;> rfl
  have hm := (projection_linear pk x ok r j).mul_left' (c := (grid : ℤ))
  have hc := h.trans (hm.add_right _)
  dsimp only
  refine ((Int.mod_modEq _ (grid : ℤ)).mul_left' (c := (q : ℤ))).trans ?_
  rw [sh] at hc
  cases hb : s.getLsbD j <;>
    simpa only [hb, Bool.false_eq_true, ite_false, ite_true, mul_zero, zero_add, center, gridResidual,
      y, Nat.cast_mul, mul_comm (q : ℤ) (grid : ℤ)] using hc

theorem decode_grid_of_small (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits)
    (r : Mask) (e : Row → ℤ) (u : GridTape) (small : ∀ j, 2*|gridResidual pk x s r e u j| < center) :
    decode x (gridCipher (response pk r e + offset s) u) = some s := by
  unfold decode
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
  exact nearest_center _ _ _ (grid_at_center pk x ok s r e u ⟨i, hi⟩) (small ⟨i,hi⟩)

theorem decode_of_small (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits)
    (t : EncryptionTape) (small : ∀ j, 2*|residual pk x s t j| < center) :
    decode x (encrypt pk s t) = some s := by
  rw [encrypt_response]
  exact decode_grid_of_small pk x ok s _ _ _ small

theorem batch_residual_bound (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits) :
    batchFailure pk x s ≤ ∑ j, mean fun t : EncryptionTape =>
      indicator (decide (center ≤ 2*|residual pk x s t j|)) := by
  have point (t : EncryptionTape) : indicator (decide (decode x (encrypt pk s t) ≠ some s)) ≤
      ∑ j, indicator (decide (center ≤ 2*|residual pk x s t j|)) := by
    by_cases h : ∀ j, 2*|residual pk x s t j| < center
    · rw [decode_of_small pk x ok s t h]
      simp only [ne_self_iff_false, decide_false, indicator, Bool.false_eq_true, ite_false]
      exact Finset.sum_nonneg fun j _ => (ind_range _).1
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact (ind_range _).2.trans (by simpa only [hj, decide_true, indicator, ite_true] using
        (Finset.single_le_sum (f := fun j => indicator (decide (center ≤ 2*|residual pk x s t j|)))
          (fun k _ => (ind_range _).1) (Finset.mem_univ j)))
  refine (mean_mono point).trans_eq ?_
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

end NuSeal.OriginalScalar
