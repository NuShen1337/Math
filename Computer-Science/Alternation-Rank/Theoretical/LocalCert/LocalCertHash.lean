import Theoretical.LocalCert.LocalCertHashModel
import Theoretical.LocalCert.LocalCertAMAM
import Theoretical.Witness.MultiRoundSimBinary
import Theoretical.Machines.BitOracle.BitPowers
import Mathlib.Algebra.Order.Ring.Pow

open scoped BigOperators

namespace NPOracle.LocalCert

open BitEmit SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue H2Lowness ProjectionBucket MultiRoundSim
  TodaExistential.Timed

section BinaryHelpers

theorem fromBits_lt {n : Nat} (bs : Transcript n) : fromBits bs < 2 ^ n := by
  induction n with
  | zero => simp [fromBits]
  | succ n ih =>
    unfold fromBits
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => bs i.castSucc)
    simp only [fromBits, Fin.val_castSucc, Fin.val_last] at h1 ⊢
    rw [pow_succ']
    cases bs (Fin.last n) <;> simp <;> omega

theorem fromBits_testBit {n : Nat} (bs : Transcript n) (i : Nat) :
    (fromBits bs).testBit i = if h : i < n then bs ⟨i, h⟩ else false := by
  induction n generalizing i with
  | zero => simp [fromBits]
  | succ n ih =>
    unfold fromBits
    rw [Fin.sum_univ_succ]
    have hrest : ∑ x : Fin n, (if bs x.succ = true then 2 ^ (x.succ : Nat) else 0) =
        2 * fromBits (fun x => bs x.succ) := by
      unfold fromBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [pow_succ']
    rw [hrest, Fin.val_zero, pow_zero]
    cases i with
    | zero =>
      cases hb : bs 0 <;> simp [hb, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : ((if bs 0 = true then 1 else 0) + 2 * fromBits (fun x => bs x.succ)) / 2 =
          fromBits (fun x => bs x.succ) := by
        cases bs 0 <;> (simp; try omega)
      rw [hdiv, ih (fun x => bs x.succ) i]
      by_cases hi : i < n
      · simp [hi, Nat.succ_lt_succ hi]
      · have h2 : ¬ i + 1 < n + 1 := by omega
        simp [hi, h2]

theorem lowBits_fromBits {n : Nat} (bs : Transcript n) :
    lowBits n (fromBits bs) = List.ofFn bs := by
  unfold lowBits
  congr 1; funext i
  rw [fromBits_testBit, dite_eq_left i.isLt]

theorem fromBits_testBit_inv {n x : Nat} (hx : x < 2 ^ n) :
    fromBits (fun i : Fin n => x.testBit i.val) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fromBits_testBit]
  by_cases hi : i < n
  · simp [hi]
  · have hlt : x < 2 ^ i := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

def fromBits_equiv (n : Nat) : Transcript n ≃ Fin (2 ^ n) where
  toFun bs := ⟨fromBits bs, fromBits_lt bs⟩
  invFun k i := k.val.testBit i.val
  left_inv bs := funext fun i => by dsimp only; rw [fromBits_testBit, dite_eq_left i.isLt]
  right_inv k := Fin.ext (fromBits_testBit_inv k.isLt)

theorem lowBits_div_two_pow (m n x : Nat) :
    lowBits n (x / 2 ^ m) = (lowBits (m + n) x).drop m := by
  apply List.ext_getElem
  · simp [lowBits]
  · intro i h1 h2
    simp only [lowBits, List.length_ofFn] at h1
    simp only [lowBits, List.getElem_drop, List.getElem_ofFn, Nat.testBit_div_two_pow, Nat.add_comm]

theorem lowBits_shr_writer {A : Type} {s : A → List Bool} {m n x : A → Nat}
    (hm : Counts s m) (_hn : Counts s n)
    (hx : Writes s (fun a => lowBits (m a + n a) (x a))) :
    Writes s (fun a => lowBits (n a) (x a / 2 ^ m a)) :=
  (hx.drop hm).eq fun a => (lowBits_div_two_pow (m a) (n a) (x a)).symm

/-- `Writes` for `lowBits (n a) (x a ^ c a)` by `c a` iterated squaring/multiplication steps. -/
theorem lowBits_pow_writer {A : Type} {s : A → List Bool} {n x c : A → Nat}
    (hn : Counts s n) (hc : Counts s c) (hx : Writes s (fun a => lowBits (n a) (x a))) :
    Writes s (fun a => lowBits (n a) (x a ^ c a)) := by
  let st (a : A) (i : Nat) := lowBits (n a) (x a ^ i)
  have h0 : Writes s (fun a => st a 0) :=
    (lowBits_of_counts hn (Counts.constant s 1)).eq fun _ => rfl
  refine Writes.boundedSteps hc hn st h0 ?_ (fun _ _ _ => by simp [st, lowBits])
  intro u src _ old
  exact (product_writer (hn.pull Sigma.fst src) old (hx.pull Sigma.fst src)).eq fun a => by
    simp [st, pow_succ]

/-- `Nat.log2 N` for `1 ≤ N < 2^B` computed as `(∑ j < B, [∃ j' ≥ j, N.testBit j']) - 1`. -/
theorem log2_eq_count {N B : Nat} (h1 : 1 ≤ N) (hB : N < 2 ^ B) :
    Nat.log2 N = (∑ j : Fin B, if decide (∃ j' : Fin B, j.val ≤ j'.val ∧ N.testBit j'.val = true)
      then 1 else 0) - 1 := by
  have hne : N ≠ 0 := by omega
  have htop : N.testBit (Nat.log2 N) = true := by
    have hlo : 1 * 2 ^ N.log2 ≤ N := by simpa using Nat.log2_self_le hne
    have hhi : N < 2 * 2 ^ N.log2 := by
      rw [← pow_succ', Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hdiv : N / 2 ^ N.log2 = 1 := Nat.div_eq_of_lt_le hlo hhi
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  have hlog_lt : Nat.log2 N < B := by
    by_contra hge
    have h1' : 2 ^ B ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide) (by omega)
    have h2' : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le hne
    omega
  have hiff (j : Fin B) : (∃ j' : Fin B, j.val ≤ j'.val ∧ N.testBit j'.val = true) ↔
      j.val < Nat.log2 N + 1 := by
    constructor
    · rintro ⟨j', hjj', htb⟩
      by_contra hgt
      have hge : Nat.log2 N + 1 ≤ j'.val := by omega
      have hlt : N < 2 ^ j'.val := by
        have h1' : N < 2 ^ (Nat.log2 N + 1) := by
          rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
        exact h1'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
      rw [Nat.testBit_lt_two_pow hlt] at htb
      cases htb
    · intro hlt
      exact ⟨⟨Nat.log2 N, hlog_lt⟩, Nat.le_of_lt_succ hlt, htop⟩
  have hsum : (∑ j : Fin B, if decide (∃ j' : Fin B, j.val ≤ j'.val ∧ N.testBit j'.val = true)
      then 1 else 0) = Nat.log2 N + 1 := by
    calc
      _ = (Finset.univ.filter fun j : Fin B => j.val < Nat.log2 N + 1).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [decide_eq_true_eq, hiff j]
      _ = ((Finset.univ.filter fun j : Fin B => j.val < Nat.log2 N + 1).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ = (Finset.range (Nat.log2 N + 1)).card := by
            congr 1; ext a
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hja⟩ => hja ▸ hj, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      _ = Nat.log2 N + 1 := Finset.card_range _
  rw [hsum, Nat.add_sub_cancel]

theorem log2_lowBits_writer {A : Type} {s : A → List Bool} {B N : A → Nat}
    (hB : Counts s B) (hN : Writes s (fun a => lowBits (B a) (N a)))
    (hpos : ∀ a, 1 ≤ N a) (hfit : ∀ a, N a < 2 ^ B a) :
    Counts s (fun a => Nat.log2 (N a)) := by
  have hinner : Tests (rowInput s B) (fun z : Rows B =>
      decide (∃ j' : Fin (B z.1), z.2.val ≤ j'.val ∧ (N z.1).testBit j'.val = true)) := by
    let BB (z : Rows B) := B z.1
    refine (Tests.some (hB.row B) (fun (z : Rows B) (j' : Fin (BB z)) =>
        decide (z.2.val ≤ j'.val) && (N z.1).testBit j'.val) ?_).same fun z => ?_
    · have col1 := (Counts.column s B).row BB
      have col2 := Counts.column (rowInput s B) BB
      have htb := low_digit ((hN.row B).row BB) (fun w => w.2) col2
      exact (col1.le col2).and htb
    · apply Bool.eq_iff_iff.mpr; simp
  exact ((hB.filter _ hinner).sub (Counts.constant s 1)).same fun a =>
    (log2_eq_count (hpos a) (hfit a)).symm

def padCoinPrefix_equiv (m n : Nat) (h : m ≤ n) :
    (Transcript m × Transcript (n - m)) ≃ Transcript n where
  toFun ab i := if hi : i.val < m then ab.1 ⟨i.val, hi⟩ else ab.2 ⟨i.val - m, by omega⟩
  invFun t := (padCoinPrefix h t, fun j => t ⟨m + j.val, by omega⟩)
  left_inv ab := by
    apply Prod.ext <;> funext i
    · simp [padCoinPrefix, i.isLt]
    · simp
  right_inv t := by
    funext i
    by_cases hi : i.val < m
    · simp [padCoinPrefix, hi]
    · simp only [hi, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

end BinaryHelpers

section AffineHash

theorem xorDot_update_flip {ℓ : Nat} (u x : Transcript ℓ) (j₀ : Fin ℓ) (v : Bool) :
    xorDot (Function.update u j₀ v) x =
      Bool.xor (xorDot (Function.update u j₀ false) x) (v && x j₀) := by
  unfold xorDot
  have hsum (b : Bool) :
      (∑ j : Fin ℓ, if Function.update u j₀ b j && x j then 1 else 0) =
      (if b && x j₀ then 1 else 0) +
      ∑ j ∈ Finset.univ.erase j₀, if u j && x j then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum v, hsum false]
  set r := ∑ j ∈ Finset.univ.erase j₀, if u j && x j = true then 1 else 0
  cases v <;> cases x j₀ <;> (apply Bool.eq_iff_iff.mpr; simp; try omega)

/-- Uniformity of a single affine hash bit `b ⊕ ⟨u, x⟩` over `𝔽₂`. -/
theorem affine_row_uniform {ℓ : Nat} (x : Transcript ℓ) (target : Bool) :
    2 * eventCount (Transcript ℓ × Bool) (fun ub => Bool.xor ub.2 (xorDot ub.1 x) = target) =
      Fintype.card (Transcript ℓ × Bool) := by
  let e : {ub : Transcript ℓ × Bool // Bool.xor ub.2 (xorDot ub.1 x) = target} ≃ Transcript ℓ :=
    { toFun := fun z => z.val.1
      invFun := fun u => ⟨(u, Bool.xor target (xorDot u x)), by cases target <;> cases xorDot u x <;> rfl⟩
      left_inv := fun ⟨⟨u, b⟩, h⟩ => Subtype.ext (Prod.ext rfl (by
        dsimp only at h ⊢
        generalize xorDot u x = dx at h ⊢
        cases b <;> cases dx <;> cases target <;> simp_all))
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, Nat.mul_comm]

/-- Pairwise independence of a single affine hash bit `b ⊕ ⟨u, x⟩` over `𝔽₂`. -/
theorem affine_row_pairwise {ℓ : Nat} {x y : Transcript ℓ} (hne : x ≠ y) (tx ty : Bool) :
    4 * eventCount (Transcript ℓ × Bool)
        (fun ub => Bool.xor ub.2 (xorDot ub.1 x) = tx ∧ Bool.xor ub.2 (xorDot ub.1 y) = ty) =
      Fintype.card (Transcript ℓ × Bool) := by
  have hex : ∃ j₀ : Fin ℓ, x j₀ ≠ y j₀ := by
    by_contra hall; apply hne; funext j; by_contra hd; exact hall ⟨j, hd⟩
  obtain ⟨j₀, hj₀⟩ := hex
  let F := {u : Transcript ℓ // u j₀ = false}
  have hpair (u : F) (v : Bool) :
      Bool.xor (xorDot (Function.update u.val j₀ v) x) (xorDot (Function.update u.val j₀ v) y) =
        Bool.xor (Bool.xor (xorDot u.val x) (xorDot u.val y)) v := by
    have hu : Function.update u.val j₀ false = u.val :=
      funext fun j => by by_cases hj : j = j₀ <;> simp [hj, u.property]
    rw [xorDot_update_flip u.val x j₀ v, xorDot_update_flip u.val y j₀ v, hu]
    generalize xorDot u.val x = ax; generalize xorDot u.val y = ay
    cases hx : x j₀ <;> cases hy : y j₀
    · exact (hj₀ (hx.trans hy.symm)).elim
    · cases ax <;> cases ay <;> cases v <;> rfl
    · cases ax <;> cases ay <;> cases v <;> rfl
    · exact (hj₀ (hx.trans hy.symm)).elim
  let e : {ub : Transcript ℓ × Bool // Bool.xor ub.2 (xorDot ub.1 x) = tx ∧
        Bool.xor ub.2 (xorDot ub.1 y) = ty} ≃ F :=
    { toFun := fun z => ⟨Function.update z.val.1 j₀ false, Function.update_self ..⟩
      invFun := fun u =>
        let v := Bool.xor (Bool.xor tx ty) (Bool.xor (xorDot u.val x) (xorDot u.val y))
        let u' := Function.update u.val j₀ v
        ⟨(u', Bool.xor tx (xorDot u' x)), by
          refine ⟨by cases tx <;> cases xorDot u' x <;> rfl, ?_⟩
          have hp := hpair u v
          change Bool.xor (Bool.xor tx (xorDot u' x)) (xorDot u' y) = ty
          change Bool.xor (xorDot u' x) (xorDot u' y) = _ at hp
          have heq : Bool.xor (xorDot u' x) (xorDot u' y) = Bool.xor tx ty := by
            rw [hp]; dsimp [v]
            cases tx <;> cases ty <;> cases xorDot u.val x <;> cases xorDot u.val y <;> rfl
          cases hx : xorDot u' x <;> cases hy : xorDot u' y <;> cases tx <;> cases ty <;> simp_all⟩
      left_inv := fun ⟨⟨u, b⟩, h1, h2⟩ => by
        apply Subtype.ext
        let u0 : F := ⟨Function.update u j₀ false, Function.update_self ..⟩
        have hu : Function.update u0.val j₀ (u j₀) = u := by
          simp [u0, Function.update_idem, Function.update_eq_self]
        have hp := hpair u0 (u j₀)
        rw [hu] at hp
        have hv : u j₀ = Bool.xor (Bool.xor tx ty) (Bool.xor (xorDot u0.val x) (xorDot u0.val y)) := by
          dsimp only at h1 h2 hp
          generalize xorDot u x = ux at h1 hp; generalize xorDot u y = uy at h2 hp
          generalize xorDot u0.val x = vx at hp ⊢; generalize xorDot u0.val y = vy at hp ⊢
          generalize u j₀ = uj at hp ⊢
          revert h1 h2 hp
          cases b <;> cases ux <;> cases uy <;> cases tx <;> cases ty <;>
            cases vx <;> cases vy <;> cases uj <;> decide
        have hu' : Function.update u0.val j₀
            (Bool.xor (Bool.xor tx ty) (Bool.xor (xorDot u0.val x) (xorDot u0.val y))) = u := by
          rw [← hv, hu]
        apply Prod.ext
        · exact hu'
        · dsimp only at h1 ⊢
          rw [hu']
          generalize xorDot u x = ux at h1 ⊢
          cases b <;> cases ux <;> cases tx <;> simp_all
      right_inv := fun u => Subtype.ext (by simp [Function.update_idem, ← u.property, Function.update_eq_self]) }
  have hF : 2 * Fintype.card F = Fintype.card (Transcript ℓ) := by
    let e2 : F × Bool ≃ Transcript ℓ :=
      { toFun := fun p => Function.update p.1.val j₀ p.2
        invFun := fun u => (⟨Function.update u j₀ false, Function.update_self ..⟩, u j₀)
        left_inv := fun ⟨u, b⟩ => Prod.ext (Subtype.ext (by simp [Function.update_idem, ← u.property, Function.update_eq_self])) (by simp)
        right_inv := fun u => by simp [Function.update_idem, Function.update_eq_self] }
    rw [← Fintype.card_congr e2, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  rw [eventCount_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  omega

/-- Product event count over independent `k` coordinates. -/
theorem eventCount_pi {k : Nat} {α : Type} [Fintype α] (P : Fin k → α → Prop) :
    eventCount (Fin k → α) (fun f => ∀ i, P i (f i)) = ∏ i : Fin k, eventCount α (P i) := by
  classical
  let e : {f : Fin k → α // ∀ i, P i (f i)} ≃ (∀ i : Fin k, {a : α // P i a}) :=
    { toFun := fun f i => ⟨f.val i, f.property i⟩
      invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eventCount_card, Nat.card_eq_fintype_card]

private def hashKeyEquiv (k ℓ : Nat) :
    (Fin k → Transcript ℓ × Bool) ≃ (Transcript (k * ℓ) × Transcript k) where
  toFun rs := (tableEquiv k ℓ (fun i => (rs i).1), fun i => (rs i).2)
  invFun ab i := (AdaptiveSATBlocks.readTable ab.1 i, ab.2 i)
  left_inv _ := funext fun i => Prod.ext (readTable_tableEquiv _ i) rfl
  right_inv ab := Prod.ext ((tableEquiv k ℓ).apply_symm_apply ab.1) rfl

/-- Uniformity of `affineHash : Transcript (k * ℓ) × Transcript k → Transcript ℓ → Transcript k`. -/
theorem affineHash_uniform {k ℓ : Nat} (x : Transcript ℓ) (u : Transcript k) :
    2 ^ k * eventCount (Transcript (k * ℓ) × Transcript k) (fun ab => affineHash ab.1 ab.2 x = u) =
      Fintype.card (Transcript (k * ℓ) × Transcript k) := by
  rw [← eventCount_equiv (hashKeyEquiv k ℓ), ← Fintype.card_congr (hashKeyEquiv k ℓ)]
  have heq : (fun rs : Fin k → Transcript ℓ × Bool =>
      affineHash (hashKeyEquiv k ℓ rs).1 (hashKeyEquiv k ℓ rs).2 x = u) =
      fun rs => ∀ i : Fin k, Bool.xor (rs i).2 (xorDot (rs i).1 x) = u i := by
    funext rs; apply propext
    simp [funext_iff, affineHash, hashKeyEquiv, readTable_tableEquiv]
  rw [heq, eventCount_pi (α := Transcript ℓ × Bool) (fun i a => Bool.xor a.2 (xorDot a.1 x) = u i),
    Fintype.card_fun, Fintype.card_fin,
    show (2 : Nat) ^ k = ∏ _i : Fin k, (2 : Nat) by simp, ← Finset.prod_mul_distrib]
  simp only [affine_row_uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pairwise independence of `affineHash` over `𝔽₂`. -/
theorem affineHash_pairwise {k ℓ : Nat} {x y : Transcript ℓ} (hne : x ≠ y)
    (u v : Transcript k) :
    4 ^ k * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => affineHash ab.1 ab.2 x = u ∧ affineHash ab.1 ab.2 y = v) =
      Fintype.card (Transcript (k * ℓ) × Transcript k) := by
  rw [← eventCount_equiv (hashKeyEquiv k ℓ), ← Fintype.card_congr (hashKeyEquiv k ℓ)]
  have heq : (fun rs : Fin k → Transcript ℓ × Bool =>
      affineHash (hashKeyEquiv k ℓ rs).1 (hashKeyEquiv k ℓ rs).2 x = u ∧
      affineHash (hashKeyEquiv k ℓ rs).1 (hashKeyEquiv k ℓ rs).2 y = v) =
      fun rs => ∀ i : Fin k, Bool.xor (rs i).2 (xorDot (rs i).1 x) = u i ∧
        Bool.xor (rs i).2 (xorDot (rs i).1 y) = v i := by
    funext rs; apply propext
    simp [funext_iff, forall_and, affineHash, hashKeyEquiv, readTable_tableEquiv]
  rw [heq, eventCount_pi (α := Transcript ℓ × Bool)
      (fun i a => Bool.xor a.2 (xorDot a.1 x) = u i ∧ Bool.xor a.2 (xorDot a.1 y) = v i),
    Fintype.card_fun, Fintype.card_fin,
    show (4 : Nat) ^ k = ∏ _i : Fin k, (4 : Nat) by simp, ← Finset.prod_mul_distrib]
  simp only [affine_row_pairwise hne, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Chebyshev lower bound for `0`-preimage hitting under `affineHash`:
if `4 * 2^k ≤ S.card`, then `Pr[∃ x ∈ S, h(x) = 0] ≥ 3/4`. -/
theorem affineHash_hit_complete {k ℓ : Nat} (S : Finset (Transcript ℓ))
    (hbig : 4 * 2 ^ k ≤ S.card) :
    4 * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => ¬ ∃ x ∈ S, affineHash ab.1 ab.2 x = fun _ => false) ≤
      Fintype.card (Transcript (k * ℓ) × Transcript k) := by
  classical
  let H := Transcript (k * ℓ) × Transcript k
  let z0 : Transcript k := fun _ => false
  let Xh (h : H) : ℝ := ∑ x ∈ S, if affineHash h.1 h.2 x = z0 then 1 else 0
  let cH : ℝ := (Fintype.card H : ℝ)
  let cS : ℝ := (S.card : ℝ)
  let cK : ℝ := (2 : ℝ) ^ k
  have hcH : 0 < cH := Nat.cast_pos.mpr Fintype.card_pos
  have hcK : 0 < cK := by positivity
  let μ : ℝ := cS / cK
  have hμ4 : 4 ≤ μ := (le_div_iff₀ hcK).mpr (by dsimp only [cK, cS]; exact_mod_cast hbig)
  have hsum1 : ∑ h : H, Xh h = cS * cH / cK := by
    simp only [Xh]
    rw [Finset.sum_comm]
    have hx (x : Transcript ℓ) : ∑ h : H, (if affineHash h.1 h.2 x = z0 then (1 : ℝ) else 0) = cH / cK := by
      have hu : cK * (eventCount H (fun h => affineHash h.1 h.2 x = z0) : ℝ) = cH := by
        dsimp only [cK, cH]; exact_mod_cast affineHash_uniform x z0
      have hc : (∑ h : H, if affineHash h.1 h.2 x = z0 then (1 : ℝ) else 0) =
          (eventCount H (fun h => affineHash h.1 h.2 x = z0) : ℝ) := by
        simp only [eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hc, eq_div_iff hcK.ne', mul_comm]; exact hu
    simp [hx, Finset.sum_const, nsmul_eq_mul, mul_div_assoc, cS]
  have hsum2 : ∑ h : H, (Xh h) ^ 2 ≤ cH * μ + cH * μ ^ 2 := by
    have hsq (h : H) : (Xh h) ^ 2 = ∑ x ∈ S, ∑ y ∈ S,
        if affineHash h.1 h.2 x = z0 ∧ affineHash h.1 h.2 y = z0 then (1 : ℝ) else 0 := by
      simp only [Xh, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : affineHash h.1 h.2 x = z0 <;> by_cases hy : affineHash h.1 h.2 y = z0 <;> simp [hx, hy]
    simp only [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ x ∈ S, ∑ h : H, ∑ y ∈ S,
        (if affineHash h.1 h.2 x = z0 ∧ affineHash h.1 h.2 y = z0 then (1 : ℝ) else 0) =
        ∑ y ∈ S, if x = y then cH / cK else cH / cK ^ 2 := by
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc : (∑ h : H, if affineHash h.1 h.2 x = z0 ∧ affineHash h.1 h.2 y = z0 then (1 : ℝ) else 0) =
          (eventCount H (fun h => affineHash h.1 h.2 x = z0 ∧ affineHash h.1 h.2 y = z0) : ℝ) := by
        simp only [eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hc]
      by_cases hxy : x = y
      · subst hxy
        have hu : cK * (eventCount H (fun h => affineHash h.1 h.2 x = z0) : ℝ) = cH := by
          dsimp only [cK, cH]; exact_mod_cast affineHash_uniform x z0
        simp only [and_self, ↓reduceIte, eq_div_iff hcK.ne', mul_comm]; exact hu
      · have hp : cK ^ 2 * (eventCount H (fun h => affineHash h.1 h.2 x = z0 ∧ affineHash h.1 h.2 y = z0) : ℝ) = cH := by
          have := affineHash_pairwise hxy z0 z0
          rw [show (4 : Nat) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at this
          dsimp only [cK, cH]; exact_mod_cast this
        simp only [hxy, ↓reduceIte, eq_div_iff (pow_ne_zero 2 hcK.ne'), mul_comm]; exact hp
    rw [Finset.sum_congr rfl hswap]
    have hdiag (x : Transcript ℓ) (hx : x ∈ S) :
        ∑ y ∈ S, (if x = y then cH / cK else cH / cK ^ 2) ≤ cH / cK + cS * (cH / cK ^ 2) := by
      have hpt (y : Transcript ℓ) : (if x = y then cH / cK else cH / cK ^ 2) ≤
          (if x = y then cH / cK else 0) + cH / cK ^ 2 := by
        have hnn : 0 ≤ cH / cK ^ 2 := div_nonneg hcH.le (sq_nonneg cK)
        split <;> linarith
      refine (Finset.sum_le_sum fun y _ => hpt y).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx, Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum hdiag).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, cS, μ]
    field_simp [hcK.ne']
  have hvar : ∑ h : H, (Xh h - μ) ^ 2 ≤ cH * μ := by
    have hexp (h : H) : (Xh h - μ) ^ 2 = (Xh h) ^ 2 - 2 * μ * Xh h + μ ^ 2 := by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cH]
    have hcs : cS * cH / cK = cH * μ := by dsimp [μ]; ring
    rw [hcs] at *
    linarith
  let miss (h : H) : Prop := ¬ ∃ x ∈ S, affineHash h.1 h.2 x = z0
  have hmark : μ ^ 2 * (eventCount H miss : ℝ) ≤ ∑ h : H, (Xh h - μ) ^ 2 := by
    have hpt (h : H) : (if miss h then μ ^ 2 else 0) ≤ (Xh h - μ) ^ 2 := by
      by_cases hm : miss h
      · have hz : Xh h = 0 := Finset.sum_eq_zero fun x hx => by
          rw [ite_eq_right (fun he => hm ⟨x, hx, he⟩)]
        simp [hm, hz]
      · simp [hm, sq_nonneg]
    refine le_trans ?_ (Finset.sum_le_sum fun h _ => hpt h)
    apply le_of_eq
    simp only [eventCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by split <;> ring
  have h4 : 4 * μ * (eventCount H miss : ℝ) ≤ μ * cH := by
    have hnn : (0 : ℝ) ≤ eventCount H miss := Nat.cast_nonneg _
    calc 4 * μ * (eventCount H miss : ℝ)
        ≤ μ ^ 2 * (eventCount H miss : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) hnn
      _ ≤ cH * μ := hmark.trans hvar
      _ = μ * cH := mul_comm _ _
  have h4' : 4 * (eventCount H miss : ℝ) ≤ cH := by
    have : μ * (4 * (eventCount H miss : ℝ)) ≤ μ * cH := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  exact_mod_cast (by dsimp only [cH, miss] at h4'; exact h4' :
    (4 : ℝ) * (eventCount H (fun h => ¬ ∃ x ∈ S, affineHash h.1 h.2 x = z0) : ℝ) ≤ (Fintype.card H : ℝ))

/-- Markov upper bound for `0`-preimage hitting under `affineHash`:
if `8 * S.card ≤ 2^k`, then `Pr[∃ x ∈ S, h(x) = 0] ≤ 1/8`. -/
theorem affineHash_hit_sound {k ℓ : Nat} (S : Finset (Transcript ℓ))
    (hsmall : 8 * S.card ≤ 2 ^ k) :
    8 * eventCount (Transcript (k * ℓ) × Transcript k)
        (fun ab => ∃ x ∈ S, affineHash ab.1 ab.2 x = fun _ => false) ≤
      Fintype.card (Transcript (k * ℓ) × Transcript k) := by
  classical
  let H := Transcript (k * ℓ) × Transcript k
  let z0 : Transcript k := fun _ => false
  have hunion : eventCount H (fun h => ∃ x ∈ S, affineHash h.1 h.2 x = z0) ≤
      ∑ x ∈ S, eventCount H (fun h => affineHash h.1 h.2 x = z0) := by
    unfold eventCount
    have hsub : Finset.univ.filter (fun h : H => ∃ x ∈ S, affineHash h.1 h.2 x = z0) =
        S.biUnion (fun x => Finset.univ.filter fun h : H => affineHash h.1 h.2 x = z0) := by
      ext h; simp
    exact (congrArg Finset.card (by ext h; simp)).trans_le
      ((hsub ▸ Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun x _ => congrArg Finset.card (by ext h; simp)))
  have hmul : 2 ^ k * eventCount H (fun h => ∃ x ∈ S, affineHash h.1 h.2 x = z0) ≤
      S.card * Fintype.card H := by
    refine (Nat.mul_le_mul_left _ hunion).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ => le_of_eq (affineHash_uniform x z0)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have h8 : 2 ^ k * (8 * eventCount H (fun h => ∃ x ∈ S, affineHash h.1 h.2 x = z0)) ≤
      2 ^ k * Fintype.card H := by
    calc _ = 8 * (2 ^ k * eventCount H (fun h => ∃ x ∈ S, affineHash h.1 h.2 x = z0)) := by ring
      _ ≤ 8 * (S.card * Fintype.card H) := Nat.mul_le_mul_left 8 hmul
      _ = (8 * S.card) * Fintype.card H := by ring
      _ ≤ 2 ^ k * Fintype.card H := Nat.mul_le_mul_right _ hsmall
  exact Nat.le_of_mul_le_mul_left h8 (Nat.two_pow_pos k)

end AffineHash

section GS86

theorem bernoulli_gap {c εDen : Nat} (hε : 1 ≤ εDen) :
    εDen ^ c + c * εDen ^ (c - 1) ≤ (εDen + 1) ^ c := by
  have hεp : (0 : ℝ) < εDen := by exact_mod_cast (show 0 < εDen by omega)
  have hnn : (0 : ℝ) ≤ 1 / (εDen : ℝ) := div_nonneg zero_le_one hεp.le
  have hb := one_add_mul_le_pow (a := (1 : ℝ) / (εDen : ℝ)) (by linarith) c
  have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hεp.le c)
  have hl : (εDen : ℝ) ^ c * (1 + (c : ℝ) * (1 / (εDen : ℝ))) =
      (εDen : ℝ) ^ c + (c : ℝ) * (εDen : ℝ) ^ (c - 1) := by
    cases c with
    | zero => simp
    | succ c => rw [pow_succ, Nat.add_sub_cancel]; field_simp [hεp.ne']
  have hr : (εDen : ℝ) ^ c * (1 + 1 / (εDen : ℝ)) ^ c = ((εDen : ℝ) + 1) ^ c := by
    rw [← mul_pow]; field_simp [hεp.ne']
  rw [hl, hr] at hmul
  exact_mod_cast (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmul :
    ((εDen ^ c + c * εDen ^ (c - 1) : Nat) : ℝ) ≤ (((εDen + 1) ^ c : Nat) : ℝ))

theorem bernoulli_64 {εDen : Nat} (hε : 1 ≤ εDen) :
    64 * εDen ^ gs86Exp εDen ≤ (εDen + 1) ^ gs86Exp εDen := by
  have h := bernoulli_gap (c := gs86Exp εDen) hε
  have hc : gs86Exp εDen = 64 * εDen := rfl
  have hc1 : 64 * εDen ^ gs86Exp εDen = gs86Exp εDen * εDen ^ (gs86Exp εDen - 1) := by
    have : ∃ m, gs86Exp εDen = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rw [hc]; omega)
    obtain ⟨m, hm⟩ := this
    rw [hm, Nat.add_sub_cancel, pow_succ', ← Nat.mul_assoc]
    exact congrArg (· * εDen ^ m) (hc.symm.trans hm)
  omega

/-- Single-trial GS86 completeness and soundness (error `≤ 1/3`). -/
theorem gs86Trial_correct {ℓ εDen M : Nat} (hε : 1 ≤ εDen) (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (M ≤ cnt →
      3 * eventCount (Transcript (gs86TrialCoins ℓ εDen))
        (fun r => ¬ ∃ y, gs86Trial ℓ εDen M mem r y = true) ≤
        Fintype.card (Transcript (gs86TrialCoins ℓ εDen))) ∧
    ((εDen + 1) * cnt < εDen * M →
      3 * eventCount (Transcript (gs86TrialCoins ℓ εDen))
        (fun r => ∃ y, gs86Trial ℓ εDen M mem r y = true) ≤
        Fintype.card (Transcript (gs86TrialCoins ℓ εDen))) := by
  classical
  intro cnt
  let d := gs86Dim ℓ εDen
  let c := gs86Exp εDen
  by_cases hsmall : M < 8
  · have hex_iff (r : Transcript (gs86TrialCoins ℓ εDen)) :
        (∃ y, gs86Trial ℓ εDen M mem r y = true) ↔ M ≤ cnt := by
      simp only [gs86Trial, dite_eq_left hsmall, List.all_eq_true, List.mem_ofFn, id_eq,
        forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, ne_eq, List.ofFn_inj]
      constructor
      · rintro ⟨y, hy⟩
        let f : Fin M → Transcript ℓ := fun i =>
          AdaptiveSATBlocks.readTable (m := 7) (n := ℓ) (readPair y).1 ⟨i.val, by omega⟩
        have hinj : Function.Injective f := by
          intro i j hij
          by_contra hne
          rcases (hy i).2 j with heq | hne'
          · exact hne (Fin.ext heq)
          · exact hne' hij
        have hsub : (Finset.univ : Finset (Fin M)).image f ⊆
            Finset.univ.filter fun w : Transcript ℓ => mem w = true := by
          intro w hw
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy i).1⟩
        exact (by simp : M = (Finset.univ : Finset (Fin M)).card).trans_le
          ((Finset.card_image_of_injective _ hinj).symm.trans_le
            ((Finset.card_le_card hsub).trans_eq (congrArg Finset.card (by ext w; simp))))
      · intro hle
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
        let eT : Fin M ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
        let rows : Fin 7 → Transcript ℓ := fun i =>
          if hi : i.val < M then (eT ⟨i.val, hi⟩).val else fun _ => false
        refine ⟨pairEquiv (7 * ℓ) d (tableEquiv 7 ℓ rows, fun _ => false), fun i => ?_⟩
        rw [readPair_pairEquiv, readTable_tableEquiv]
        simp only [rows, dite_eq_left i.isLt]
        have hmemT : mem (eT i).val = true := by
          have hm := hTsub (eT i).property
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm
        refine ⟨hmemT, fun j => ?_⟩
        rw [readTable_tableEquiv]
        simp only [dite_eq_left j.isLt]
        by_cases hij : i.val = j.val
        · exact Or.inl hij
        · exact Or.inr fun heq => hij (congrArg Fin.val (eT.injective (Subtype.ext heq)))
    constructor
    · intro hle
      have : (fun r => ¬ ∃ y, gs86Trial ℓ εDen M mem r y = true) = fun _ => False :=
        funext fun r => propext (iff_false_intro (not_not.mpr ((hex_iff r).mpr hle)))
      rw [this]; simp [eventCount]
    · intro hlt
      have hn : ¬ M ≤ cnt := by nlinarith
      have : (fun r => ∃ y, gs86Trial ℓ εDen M mem r y = true) = fun _ => False :=
        funext fun r => propext (iff_false_intro fun h => hn ((hex_iff r).mp h))
      rw [this]; simp [eventCount]
  · by_cases hfit : M ≤ 2 ^ ℓ
    · let k := gs86HashBits ℓ εDen M
      have hk_le : k ≤ d := Nat.min_le_right _ _
      have hc_pos : 1 ≤ c := by dsimp [c, gs86Exp]; omega
      have hMc_le : M ^ c ≤ 2 ^ d := by
        calc M ^ c ≤ (2 ^ ℓ) ^ c := Nat.pow_le_pow_left hfit c
          _ = 2 ^ d := by rw [← pow_mul, Nat.mul_comm]; rfl
      have hlog_le : Nat.log2 (M ^ c) ≤ d := by
        by_cases he : M ^ c = 2 ^ d
        · rw [he, Nat.log2_two_pow]
        · have hlt : M ^ c < 2 ^ d := lt_of_le_of_ne hMc_le he
          by_contra hgt
          have := Nat.log2_self_le (pow_ne_zero c (by omega : M ≠ 0))
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ Nat.log2 (M ^ c) by omega)
          omega
      have hk_eq : k = Nat.log2 (M ^ c) - 2 := by
        dsimp only [k, gs86HashBits]; exact min_eq_left ((Nat.sub_le _ 2).trans hlog_le)
      have hMc_ge8 : 8 ≤ M ^ c :=
        (by decide : 8 ≤ 8 ^ 1).trans ((Nat.pow_le_pow_right (by decide) hc_pos).trans
          (Nat.pow_le_pow_left (by omega) c))
      have hlog_ge3 : 3 ≤ Nat.log2 (M ^ c) := by
        rw [Nat.le_log2 (by omega)]; exact hMc_ge8
      have h4k : 4 * 2 ^ k ≤ M ^ c := by
        have : 4 * 2 ^ k = 2 ^ (Nat.log2 (M ^ c)) := by
          rw [hk_eq, show (4 : Nat) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [this]; exact Nat.log2_self_le (by omega)
      have h8k : M ^ c < 8 * 2 ^ k := by
        have : 8 * 2 ^ k = 2 ^ (Nat.log2 (M ^ c) + 1) := by
          rw [hk_eq, show (8 : Nat) = 2 ^ 3 by rfl, ← pow_add, show 3 + (Nat.log2 (M ^ c) - 2) = Nat.log2 (M ^ c) + 1 by omega]
        rw [this, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ c)
      let Sbig : Finset (Transcript d) := Finset.univ.filter fun y =>
        ∀ i : Fin c, mem (AdaptiveSATBlocks.readTable (m := c) (n := ℓ) y i) = true
      have hSbig_card : Sbig.card = cnt ^ c := by
        let e : (Fin c → {w : Transcript ℓ // mem w = true}) ≃ Sbig :=
          { toFun := fun f => ⟨tableEquiv c ℓ (fun i => (f i).val),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by rw [readTable_tableEquiv]; exact (f i).property⟩⟩
            invFun := fun y i => ⟨AdaptiveSATBlocks.readTable y.val i, (Finset.mem_filter.mp y.property).2 i⟩
            left_inv := fun f => funext fun i => Subtype.ext (readTable_tableEquiv _ i)
            right_inv := fun y => Subtype.ext ((tableEquiv c ℓ).apply_symm_apply y.val) }
        rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        congr 1; dsimp only [cnt, eventCount]; rw [Fintype.card_subtype]; congr 1; ext w; simp
      let eCoins : ((Transcript (k * d) × Transcript k) ×
          (Transcript (d * d - k * d) × Transcript (d - k))) ≃ Transcript (gs86TrialCoins ℓ εDen) :=
        { toFun := fun p => pairEquiv (d * d) d
            (padCoinPrefix_equiv (k * d) (d * d) (Nat.mul_le_mul_right d hk_le) (p.1.1, p.2.1),
             padCoinPrefix_equiv k d hk_le (p.1.2, p.2.2))
          invFun := fun r =>
            let sp := readPair (m := d * d) (n := d) r
            let sA := (padCoinPrefix_equiv (k * d) (d * d) (Nat.mul_le_mul_right d hk_le)).symm sp.1
            let sb := (padCoinPrefix_equiv k d hk_le).symm sp.2
            ((sA.1, sb.1), (sA.2, sb.2))
          left_inv := fun ⟨⟨A, b⟩, ⟨rA, rb⟩⟩ => by simp [readPair_pairEquiv]
          right_inv := fun r => by
            dsimp only
            rw [Prod.mk.eta, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact (pairEquiv (d * d) d).right_inv r }
      have hev (P : (Transcript (k * d) × Transcript k) → Prop)
          (hP : 4 * eventCount (Transcript (k * d) × Transcript k) P ≤
            Fintype.card (Transcript (k * d) × Transcript k)) :
          3 * eventCount (Transcript (gs86TrialCoins ℓ εDen)) (fun r => P (eCoins.symm r).1) ≤
            Fintype.card (Transcript (gs86TrialCoins ℓ εDen)) := by
        rw [← eventCount_equiv eCoins, ← Fintype.card_congr eCoins]
        simp only [Equiv.symm_apply_apply, Fintype.card_prod]
        rw [eventCount_pair (P := fun x : (Transcript (k * d) × Transcript k) ×
          (Transcript (d * d - k * d) × Transcript (d - k)) => P x.1)]
        have hconst (ab : Transcript (k * d) × Transcript k) :
            eventCount (Transcript (d * d - k * d) × Transcript (d - k)) (fun _ => P ab) =
              if P ab then Fintype.card (Transcript (d * d - k * d) × Transcript (d - k)) else 0 := by
          by_cases hp : P ab <;> simp [eventCount, hp]
        simp only [hconst]
        have hsum : (∑ ab : Transcript (k * d) × Transcript k,
            if P ab then Fintype.card (Transcript (d * d - k * d) × Transcript (d - k)) else 0) =
            eventCount (Transcript (k * d) × Transcript k) P *
              Fintype.card (Transcript (d * d - k * d) × Transcript (d - k)) := by
          simp only [eventCount, Finset.card_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ab _ => by by_cases hp : P ab <;> simp [hp]
        rw [hsum]
        have h3 : 3 * eventCount (Transcript (k * d) × Transcript k) P ≤
            Fintype.card (Transcript (k * d) × Transcript k) := by omega
        simp only [← Fintype.card_prod]
        rw [Fintype.card_prod (Transcript (k * d) × Transcript k), ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h3
      have hacc_iff (r : Transcript (gs86TrialCoins ℓ εDen)) :
          (∃ y, gs86Trial ℓ εDen M mem r y = true) ↔
            ∃ y ∈ Sbig, affineHash (eCoins.symm r).1.1 (eCoins.symm r).1.2 y = fun _ => false := by
        simp only [gs86Trial, dite_eq_right hsmall, ite_eq_left hfit, Bool.and_eq_true,
          List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff,
          Bool.not_eq_true']
        constructor
        · rintro ⟨pr, h1, h2⟩
          exact ⟨(readPair pr).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, funext h2⟩
        · rintro ⟨y, hy, hz⟩
          refine ⟨pairEquiv (7 * ℓ) d (fun _ => false, y), ?_⟩
          rw [readPair_pairEquiv]
          exact ⟨(Finset.mem_filter.mp hy).2, fun i => congrFun hz i⟩
      constructor
      · intro hle
        have hSc : M ^ c ≤ Sbig.card := by rw [hSbig_card]; exact Nat.pow_le_pow_left hle c
        obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hSc
        have h4 := affineHash_hit_complete S' (by rw [hS'card]; exact h4k)
        have hmono : eventCount (Transcript (gs86TrialCoins ℓ εDen))
            (fun r => ¬ ∃ y, gs86Trial ℓ εDen M mem r y = true) ≤
            eventCount (Transcript (gs86TrialCoins ℓ εDen))
              (fun r => ¬ ∃ x ∈ S', affineHash (eCoins.symm r).1.1 (eCoins.symm r).1.2 x = fun _ => false) :=
          eventCount_mono fun r hr ⟨x, hx, hz⟩ => hr ((hacc_iff r).mpr ⟨x, hS'sub hx, hz⟩)
        exact (Nat.mul_le_mul_left 3 hmono).trans (hev _ h4)
      · intro hlt
        have hpow : (εDen + 1) ^ c * Sbig.card < εDen ^ c * M ^ c := by
          rw [hSbig_card, ← Nat.mul_pow, ← Nat.mul_pow]
          exact Nat.pow_lt_pow_left hlt (by omega)
        have h64 : 64 * εDen ^ c * Sbig.card ≤ (εDen + 1) ^ c * Sbig.card :=
          Nat.mul_le_mul_right _ (bernoulli_64 hε)
        have hεc_pos : 0 < εDen ^ c := Nat.pow_pos (by omega)
        have hSlt : 64 * Sbig.card < M ^ c := by
          have : εDen ^ c * (64 * Sbig.card) < εDen ^ c * M ^ c := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
        have h8 := affineHash_hit_sound (k := k) Sbig (by omega)
        refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => (hacc_iff r).mp hr)).trans ?_
        exact hev _ ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans h8)
    · constructor
      · intro hle
        have hcnt_le : cnt ≤ 2 ^ ℓ :=
          (eventCount_le_card _).trans_eq (by simp [Transcript])
        omega
      · intro _
        have : (fun r => ∃ y, gs86Trial ℓ εDen M mem r y = true) = fun _ => False :=
          funext fun r => propext (iff_false_intro fun ⟨y, hy⟩ => by
            simp [gs86Trial, hsmall, hfit] at hy)
        rw [this]; simp [eventCount]

/-- Amplified Goldwasser–Sipser (GS86) approximate set-size lower bound protocol:
error `≤ 1 / δInv` for both completeness (`M ≤ |S|`) and soundness (`(εDen + 1) * |S| < εDen * M`)
whenever `1 ≤ εDen` and `1 ≤ δInv`. -/
theorem gs86Check_correct {ℓ εDen δInv M : Nat} (hε : 1 ≤ εDen)
    (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (M ≤ cnt →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ¬ ∃ y, gs86Check ℓ εDen δInv M mem r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) ∧
    ((εDen + 1) * cnt < εDen * M →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ∃ y, gs86Check ℓ εDen δInv M mem r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) := by
  intro cnt
  have hlog : δInv ≤ 2 ^ Nat.clog 2 (δInv + 1) :=
    (Nat.le_succ δInv).trans (Nat.le_pow_clog (by decide) (δInv + 1))
  have ht := gs86Trial_correct (M := M) hε mem
  have ha := am_majority_amplify_pow_two (gs86Trial ℓ εDen M mem) (Nat.clog 2 (δInv + 1))
  exact ⟨fun h => (Nat.mul_le_mul_right _ hlog).trans (ha.1 (ht.1 h)),
    fun h => (Nat.mul_le_mul_right _ hlog).trans (ha.2 (ht.2 h))⟩

theorem gs86_counts {A : Type} {s : A → List Bool} {ℓ εDen δInv : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (hδ : Counts s δInv) :
    Counts s (fun a => gs86Coins (ℓ a) (εDen a) (δInv a)) ∧
    Counts s (fun a => gs86Proof (ℓ a) (εDen a) (δInv a)) := by
  have hd := ((Counts.constant s 64).mul hε).mul hℓ
  have hrep := (Counts.constant s 6).mul ((hδ.add (Counts.constant s 1)).clog)
  have h2r := (Counts.constant s 2).mul hrep
  exact ⟨h2r.mul ((hd.mul hd).add hd), h2r.mul (((Counts.constant s 7).mul hℓ).add hd)⟩

set_option maxHeartbeats 800000 in
/-- Uniform `BitEmit` compilation of the single-trial GS86 verifier. -/
theorem gs86Trial_writer {A : Type} {s : A → List Bool} {ℓ εDen uW M : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (huW : Counts s uW)
    (hM : Writes s (fun a => lowBits (uW a) (M a))) (hMfit : ∀ a, M a < 2 ^ uW a)
    (mem : ∀ a, Transcript (ℓ a) → Bool)
    (hmem : ∀ {Y : Type} {t : Y → List Bool} (u : Y → A) (w : ∀ y, Transcript (ℓ (u y))),
      Writes t (fun y => s (u y)) → Writes t (fun y => List.ofFn (w y)) →
      Tests t (fun y => mem (u y) (w y)))
    (coins : ∀ a, Transcript (gs86TrialCoins (ℓ a) (εDen a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (gs86TrialProof (ℓ a) (εDen a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => gs86Trial (ℓ a) (εDen a) (M a) (mem a) (coins a) (proof a)) := by
  have hc : Counts s (fun a => gs86Exp (εDen a)) := (Counts.constant s 64).mul hε
  have hd : Counts s (fun a => gs86Dim (ℓ a) (εDen a)) := hc.mul hℓ
  have h7ℓ : Counts s (fun a => 7 * ℓ a) := (Counts.constant s 7).mul hℓ
  obtain ⟨hsmPr, hbigPr⟩ := Writes.blocks (n := fun a => gs86Dim (ℓ a) (εDen a)) h7ℓ hproof
  have hw4 : Counts s (fun a => uW a + 4) := huW.add (Counts.constant s 4)
  have hMw4 := lowBits_resize hw4 hM hMfit
  have hMlt8 : Tests s (fun a => decide (M a < 8)) :=
    lowBits_lt hMw4 (lowBits_of_counts hw4 (Counts.constant s 8))
      (fun a => (hMfit a).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (fun a => (by decide : 8 < 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hsmBranch : Tests (fun z : {a : A // M a < 8} => s z.1) (fun z =>
      gs86Trial (ℓ z.1) (εDen z.1) (M z.1) (mem z.1) (coins z.1) (proof z.1)) := by
    let B := {a : A // M a < 8}
    let sb (z : B) := s z.1
    have hMb : Counts sb (fun z => M z.1) :=
      counts_of_lowBits (huW.reindex Subtype.val) (hM.reindex Subtype.val)
        (fun z => hMfit z.1) (Counts.constant sb 7) (fun z => Nat.le_of_lt_succ z.2)
    have hℓb : Counts sb (fun z => ℓ z.1) := hℓ.reindex (fun z : B => z.1)
    have hsmB := hsmPr.reindex (fun z : B => z.1)
    refine (Tests.allBits hMb (fun z i =>
      let wi := AdaptiveSATBlocks.readTable (m := 7) (n := ℓ z.1) (readPair (proof z.1)).1 ⟨i.val, by have := i.isLt; have := z.2; omega⟩
      mem z.1 wi && (List.ofFn fun j : Fin (M z.1) =>
        decide (i.val = j.val) || decide (List.ofFn wi ≠ List.ofFn
          (AdaptiveSATBlocks.readTable (m := 7) (n := ℓ z.1) (readPair (proof z.1)).1 ⟨j.val, by have := j.isLt; have := z.2; omega⟩))).all id) ?_).same fun z => by
      simp [gs86Trial, z.2]
    let Mb (z : B) := M z.1
    have col1 := Counts.column sb Mb
    have hwi := Writes.subrow (m := fun _ : Rows Mb => 7) (hℓb.row Mb) (hsmB.row Mb)
      (fun r => (⟨r.2.val, Nat.lt_of_lt_of_le r.2.isLt (Nat.le_of_lt_succ r.1.2)⟩ : Fin 7)) col1
    have hm1 := hmem (fun r : Rows Mb => r.1.1) _ ((Writes.input sb).row Mb) hwi
    let Mb2 (r : Rows Mb) := M r.1.1
    have hdistinct : Tests (rowInput sb Mb) (fun r =>
        (List.ofFn fun j : Fin (Mb2 r) =>
          decide (r.2.val = j.val) || decide (List.ofFn
            (AdaptiveSATBlocks.readTable (m := 7) (n := ℓ r.1.1) (readPair (proof r.1.1)).1
              ⟨r.2.val, Nat.lt_of_lt_of_le r.2.isLt (Nat.le_of_lt_succ r.1.2)⟩) ≠
            List.ofFn (AdaptiveSATBlocks.readTable (m := 7) (n := ℓ r.1.1) (readPair (proof r.1.1)).1
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.1.2)⟩))).all id) := by
      refine Tests.allBits (hMb.row Mb) _ ?_
      have col2 := Counts.column (rowInput sb Mb) Mb2
      have hwj := Writes.subrow (m := fun _ : Rows Mb2 => 7) ((hℓb.row Mb).row Mb2)
        ((hsmB.row Mb).row Mb2)
        (fun w => (⟨w.2.val, Nat.lt_of_lt_of_le w.2.isLt (Nat.le_of_lt_succ w.1.1.2)⟩ : Fin 7)) col2
      have heq := (col1.row Mb2).equal col2
      have hneq := ((hwi.row Mb2).equalWord hwj).not
      exact (heq.or hneq).same fun w => by simp
    exact hm1.and hdistinct
  have hgeBranch : Tests (fun z : {a : A // ¬ M a < 8} => s z.1) (fun z =>
      gs86Trial (ℓ z.1) (εDen z.1) (M z.1) (mem z.1) (coins z.1) (proof z.1)) := by
    let B := {a : A // ¬ M a < 8}
    let sb (z : B) := s z.1
    have hℓb : Counts sb (fun z => ℓ z.1) := hℓ.reindex (fun z : B => z.1)
    have hcb : Counts sb (fun z => gs86Exp (εDen z.1)) := hc.reindex (fun z : B => z.1)
    have hdb : Counts sb (fun z => gs86Dim (ℓ z.1) (εDen z.1)) := hd.reindex (fun z : B => z.1)
    have huWb : Counts sb (fun z => uW z.1) := huW.reindex (fun z : B => z.1)
    have hMb := hM.reindex (fun z : B => z.1)
    have hwL : Counts sb (fun z => uW z.1 + (ℓ z.1 + 1)) := huWb.add (hℓb.add (Counts.constant sb 1))
    have hMle : Tests sb (fun z => decide (M z.1 ≤ 2 ^ ℓ z.1)) :=
      lowBits_le (lowBits_resize hwL hMb (fun z => hMfit z.1)) (two_pow_writer hwL hℓb)
        (fun z => (hMfit z.1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        (fun z => Nat.pow_lt_pow_right (by decide) (by omega))
    have hfalse : Tests (fun z : {z : B // ¬ M z.1 ≤ 2 ^ ℓ z.1} => sb z.1) (fun z =>
        gs86Trial (ℓ z.1.1) (εDen z.1.1) (M z.1.1) (mem z.1.1) (coins z.1.1) (proof z.1.1)) :=
      (Tests.fixed _ false).same fun z => by simp [gs86Trial, z.1.2, z.2]
    refine Writes.decideCases hMle ?_ hfalse
    change Tests (fun w : {z : B // M z.1 ≤ 2 ^ ℓ z.1} => sb w.1) _
    let C := {z : B // M z.1 ≤ 2 ^ ℓ z.1}
    let sc (w : C) := s w.1.1
    have hℓc : Counts sc (fun w => ℓ w.1.1) := hℓb.reindex (fun w : C => w.1)
    have hcc : Counts sc (fun w => gs86Exp (εDen w.1.1)) := hcb.reindex (fun w : C => w.1)
    have hdc : Counts sc (fun w => gs86Dim (ℓ w.1.1) (εDen w.1.1)) := hdb.reindex (fun w : C => w.1)
    have hd1 := hdc.add (Counts.constant sc 1)
    have hMc : Writes sc (fun w => lowBits (gs86Dim (ℓ w.1.1) (εDen w.1.1) + 1) (M w.1.1)) :=
      lowBits_resize hd1 (hMb.reindex (fun w : C => w.1)) (fun w => hMfit w.1.1)
    have hMpow := lowBits_pow_writer hd1 hcc hMc
    have hMpow_pos (w : C) : 1 ≤ M w.1.1 ^ gs86Exp (εDen w.1.1) :=
      Nat.one_le_pow _ _ (by have := w.1.2; omega)
    have hMpow_fit (w : C) : M w.1.1 ^ gs86Exp (εDen w.1.1) < 2 ^ (gs86Dim (ℓ w.1.1) (εDen w.1.1) + 1) := by
      calc M w.1.1 ^ gs86Exp (εDen w.1.1)
          ≤ (2 ^ ℓ w.1.1) ^ gs86Exp (εDen w.1.1) := Nat.pow_le_pow_left w.2 _
        _ = 2 ^ gs86Dim (ℓ w.1.1) (εDen w.1.1) := by rw [← pow_mul, Nat.mul_comm]; rfl
        _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hk : Counts sc (fun w => gs86HashBits (ℓ w.1.1) (εDen w.1.1) (M w.1.1)) :=
      Counts.min ((log2_lowBits_writer hd1 hMpow hMpow_pos hMpow_fit).sub (Counts.constant sc 2)) hdc
    let hcoinC := hcoins.reindex (fun w : C => w.1.1)
    let hyC := hbigPr.reindex (fun w : C => w.1.1)
    obtain ⟨hA0, hb0⟩ := Writes.blocks (n := fun w : C => gs86Dim (ℓ w.1.1) (εDen w.1.1))
      (hdc.mul hdc) hcoinC
    have hA := prefix_writer (hk.mul hdc) (fun w => Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) _ hA0
    have hb := prefix_writer hk (fun w => Nat.min_le_right _ _) _ hb0
    have hmemAll : Tests sc (fun w =>
        (List.ofFn fun i : Fin (gs86Exp (εDen w.1.1)) =>
          mem w.1.1 (AdaptiveSATBlocks.readTable (readPair (proof w.1.1)).2 i)).all id) := by
      let Cc (w : C) := gs86Exp (εDen w.1.1)
      refine Tests.allBits hcc _ ?_
      have hwi := Writes.subrow (m := fun r : Rows Cc => Cc r.1) (hℓc.row Cc) (hyC.row Cc)
        (fun r => r.2) (Counts.column sc Cc)
      exact hmem (fun r : Rows Cc => r.1.1.1) _ ((Writes.input sc).row Cc) hwi
    have hhashAll : Tests sc (fun w =>
        let k := gs86HashBits (ℓ w.1.1) (εDen w.1.1) (M w.1.1)
        let sp := readPair (coins w.1.1)
        let A := padCoinPrefix (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) sp.1
        let b := padCoinPrefix (Nat.min_le_right _ _) sp.2
        (List.ofFn fun i : Fin k => !(affineHash A b (readPair (proof w.1.1)).2 i)).all id) := by
      let Kk (w : C) := gs86HashBits (ℓ w.1.1) (εDen w.1.1) (M w.1.1)
      refine Tests.allBits hk _ ?_
      have colK := Counts.column sc Kk
      have hbi := Tests.digit (hb.row Kk) (fun r => r.2) colK
      have hAi := Writes.subrow (m := fun r : Rows Kk => Kk r.1) (hdc.row Kk) (hA.row Kk)
        (fun r => r.2) colK
      have hyR := hyC.row Kk
      let Dd (r : Rows Kk) := gs86Dim (ℓ r.1.1.1) (εDen r.1.1.1)
      have hdot_cnt := (hdc.row Kk).filter (fun (r : Rows Kk) (j : Fin (Dd r)) =>
          AdaptiveSATBlocks.readTable (padCoinPrefix (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
            (readPair (coins r.1.1.1)).1) r.2 j && (readPair (proof r.1.1.1)).2 j) (by
        have colD := Counts.column (rowInput sc Kk) Dd
        have ha := Tests.digit (hAi.row Dd) (fun q => q.2) colD
        have hx := Tests.digit (hyR.row Dd) (fun q => q.2) colD
        exact ha.and hx)
      have hdot := (hdot_cnt.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)
      exact (hbi.xor hdot).not
    exact (hmemAll.and hhashAll).same fun w => by
      dsimp only [gs86Trial]; rw [dite_eq_right w.1.2, ite_eq_left w.2]; rfl
  exact Writes.decideCases hMlt8 hsmBranch hgeBranch

/-- Uniform `BitEmit` compilation of the amplified GS86 verifier. -/
theorem gs86Check_writer {A : Type} {s : A → List Bool} {ℓ εDen δInv uW M : A → Nat}
    (hℓ : Counts s ℓ) (hε : Counts s εDen) (hδ : Counts s δInv) (huW : Counts s uW)
    (hM : Writes s (fun a => lowBits (uW a) (M a))) (hMfit : ∀ a, M a < 2 ^ uW a)
    (mem : ∀ a, Transcript (ℓ a) → Bool)
    (hmem : ∀ {Y : Type} {t : Y → List Bool} (u : Y → A) (w : ∀ y, Transcript (ℓ (u y))),
      Writes t (fun y => s (u y)) → Writes t (fun y => List.ofFn (w y)) →
      Tests t (fun y => mem (u y) (w y)))
    (coins : ∀ a, Transcript (gs86Coins (ℓ a) (εDen a) (δInv a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (gs86Proof (ℓ a) (εDen a) (δInv a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => gs86Check (ℓ a) (εDen a) (δInv a) (M a) (mem a) (coins a) (proof a)) := by
  have hrep : Counts s (fun a => gs86Rep (δInv a)) :=
    (Counts.constant s 6).mul ((hδ.add (Counts.constant s 1)).clog)
  let Rk (a : A) := 2 * gs86Rep (δInv a)
  have h2r : Counts s Rk := (Counts.constant s 2).mul hrep
  have hd := ((Counts.constant s 64).mul hε).mul hℓ
  have htc : Counts s (fun a => gs86TrialCoins (ℓ a) (εDen a)) := (hd.mul hd).add hd
  have htp : Counts s (fun a => gs86TrialProof (ℓ a) (εDen a)) := ((Counts.constant s 7).mul hℓ).add hd
  have hrow : Tests (rowInput s Rk) (fun z =>
      gs86Trial (ℓ z.1) (εDen z.1) (M z.1) (mem z.1)
        (AdaptiveSATBlocks.readTable (coins z.1) z.2)
        (AdaptiveSATBlocks.readTable (proof z.1) z.2)) := by
    have col := Counts.column s Rk
    have hci := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (htc.row Rk) (hcoins.row Rk) (fun z => z.2) col
    have hpi := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (htp.row Rk) (hproof.row Rk) (fun z => z.2) col
    exact gs86Trial_writer (hℓ.row Rk) (hε.row Rk) (huW.row Rk) (hM.row Rk) (fun z => hMfit z.1)
      (fun z => mem z.1)
      (fun u w hs hw => hmem (fun y => (u y).1) w (((Writes.input s).row Rk).pull u hs) hw)
      _ hci _ hpi
  exact hrep.lt (Counts.filter (n := Rk) h2r
    (fun a i => gs86Trial (ℓ a) (εDen a) (M a) (mem a)
      (AdaptiveSATBlocks.readTable (coins a) i) (AdaptiveSATBlocks.readTable (proof a) i)) hrow)

end GS86

section ApproxUpperBound

/-- Majority amplification of `ApproxUpperBoundAM` from error `≤ 1/3` to error `≤ 1 / δInv`. -/
theorem approxUpperBound_amplify {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {t : List Bool} (ht : GoodCtx t) {U εDen δInv : Nat}
    (hε : 4 ≤ εDen) (hU1 : 1 ≤ U) (hU2 : U ≤ 2 ^ witLen t.length) :
    (witCount witLen ver t ≤ U →
      δInv * eventCount (Transcript (P.ampCoins t.length εDen δInv))
        (fun r => ¬ ∃ y, P.ampCheck t U εDen δInv r y = true) ≤
        Fintype.card (Transcript (P.ampCoins t.length εDen δInv))) ∧
    ((εDen + 1) * U < εDen * witCount witLen ver t →
      δInv * eventCount (Transcript (P.ampCoins t.length εDen δInv))
        (fun r => ∃ y, P.ampCheck t U εDen δInv r y = true) ≤
        Fintype.card (Transcript (P.ampCoins t.length εDen δInv))) := by
  have hlog : δInv ≤ 2 ^ Nat.clog 2 (δInv + 1) :=
    (Nat.le_succ δInv).trans (Nat.le_pow_clog (by decide) (δInv + 1))
  have ha := am_majority_amplify_pow_two (P.check t U εDen) (Nat.clog 2 (δInv + 1))
  exact ⟨fun h => (Nat.mul_le_mul_right _ hlog).trans (ha.1 (P.complete t ht U εDen hε hU1 hU2 h)),
    fun h => (Nat.mul_le_mul_right _ hlog).trans (ha.2 (P.sound t ht U εDen hε hU1 hU2 h))⟩

theorem approxUpperBound_amp_counts {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {A : Type} {s t : A → List Bool} {εDen δInv : A → Nat}
    (ht : Writes s t) (hε : Counts s εDen) (hδ : Counts s δInv) :
    Counts s (fun a => P.ampCoins (t a).length (εDen a) (δInv a)) ∧
    Counts s (fun a => P.ampProof (t a).length (εDen a) (δInv a)) := by
  have h2r : Counts s (fun a => 2 * gs86Rep (δInv a)) :=
    (Counts.constant s 2).mul ((Counts.constant s 6).mul ((hδ.add (Counts.constant s 1)).clog))
  have hc := P.coins_counts.pull (fun a => (t a, εDen a)) (ht.pair hε.unary)
  have hp := P.proof_counts.pull (fun a => (t a, εDen a)) (ht.pair hε.unary)
  exact ⟨h2r.mul hc, h2r.mul hp⟩

theorem approxUpperBound_amp_writer {witLen : Nat → Nat} {ver : List Bool → List Bool → Bool}
    {GoodCtx : List Bool → Prop} (P : ApproxUpperBoundAM witLen ver GoodCtx)
    {A : Type} {s t : A → List Bool} {U εDen δInv : A → Nat}
    (ht : Writes s t) (hε : Counts s εDen) (hδ : Counts s δInv)
    (hU : Writes s (fun a => lowBits (witLen (t a).length + 1) (U a)))
    (hUfit : ∀ a, U a ≤ 2 ^ witLen (t a).length)
    (coins : ∀ a, Transcript (P.ampCoins (t a).length (εDen a) (δInv a)))
    (hcoins : Writes s (fun a => List.ofFn (coins a)))
    (proof : ∀ a, Transcript (P.ampProof (t a).length (εDen a) (δInv a)))
    (hproof : Writes s (fun a => List.ofFn (proof a))) :
    Tests s (fun a => P.ampCheck (t a) (U a) (εDen a) (δInv a) (coins a) (proof a)) := by
  have hrep : Counts s (fun a => gs86Rep (δInv a)) :=
    (Counts.constant s 6).mul ((hδ.add (Counts.constant s 1)).clog)
  let Rk (a : A) := 2 * gs86Rep (δInv a)
  have h2r : Counts s Rk := (Counts.constant s 2).mul hrep
  have hc := P.coins_counts.pull (fun a => (t a, εDen a)) (ht.pair hε.unary)
  have hp := P.proof_counts.pull (fun a => (t a, εDen a)) (ht.pair hε.unary)
  have hrow : Tests (rowInput s Rk) (fun z =>
      P.check (t z.1) (U z.1) (εDen z.1)
        (AdaptiveSATBlocks.readTable (coins z.1) z.2)
        (AdaptiveSATBlocks.readTable (proof z.1) z.2)) := by
    have col := Counts.column s Rk
    have hci := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hc.row Rk) (hcoins.row Rk) (fun z => z.2) col
    have hpi := Writes.subrow (m := fun z : Rows Rk => Rk z.1) (hp.row Rk) (hproof.row Rk) (fun z => z.2) col
    exact P.check_tests.pull
      (fun z : Rows Rk => ⟨⟨(t z.1, U z.1, εDen z.1), hUfit z.1⟩,
        AdaptiveSATBlocks.readTable (coins z.1) z.2,
        AdaptiveSATBlocks.readTable (proof z.1) z.2⟩)
      ((ht.row Rk).pair ((hε.row Rk).unary.pair ((hU.row Rk).pair (hci.pair hpi))))
  exact hrep.lt (Counts.filter (n := Rk) h2r
    (fun a i => P.check (t a) (U a) (εDen a)
      (AdaptiveSATBlocks.readTable (coins a) i) (AdaptiveSATBlocks.readTable (proof a) i)) hrow)

/-- Zero-error `ApproxUpperBoundAM` instance whenever the witness count `N(t)` is
directly computable in polynomial-time binary (`lowBits`). -/
noncomputable def approxUpperBound_of_exact_count {witLen : Nat → Nat}
    {ver : List Bool → List Bool → Bool} (GoodCtx : List Bool → Prop)
    (hcnt : Writes (id : List Bool → List Bool)
      (fun t => lowBits (witLen t.length + 1) (witCount witLen ver t))) :
    ApproxUpperBoundAM witLen ver GoodCtx where
  coins _ _ := 0
  proof _ _ := 0
  check t U _ _ _ := decide (witCount witLen ver t ≤ U)
  coins_counts := Counts.constant _ 0
  proof_counts := Counts.constant _ 0
  check_tests := by
    let src := upperBoundWord (witLen := witLen) (coins := fun _ _ => 0) (proof := fun _ _ => 0)
    obtain ⟨ht, h1⟩ := read_frame (s := src) (w := fun a => a.1.val.1)
      (r := fun a => frame (unary a.1.val.2.2) (frame (natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
        (frame (List.ofFn a.2.1) (List.ofFn a.2.2)))) (Writes.input src)
    obtain ⟨_, h2⟩ := read_frame (s := src) (w := fun a => unary a.1.val.2.2)
      (r := fun a => frame (natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
        (frame (List.ofFn a.2.1) (List.ofFn a.2.2))) h1
    obtain ⟨hU, _⟩ := read_frame (s := src)
      (w := fun a => natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
      (r := fun a => frame (List.ofFn a.2.1) (List.ofFn a.2.2)) h2
    have hN := hcnt.pull (fun a : UpperBoundInput witLen (fun _ _ => 0) (fun _ _ => 0) => a.1.val.1) ht
    refine lowBits_le hN hU (fun a => ?_) (fun a => ?_)
    · exact ((eventCount_le_card _).trans_eq (by simp [Transcript])).trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · exact a.1.property.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  complete t _ U _ _ _ _ hle := by
    have : (fun _ : Transcript 0 => ¬ ∃ _ : Transcript 0, decide (witCount witLen ver t ≤ U) = true) =
        fun _ => False := funext fun _ => propext (iff_false_intro (by simp [hle]))
    rw [this]; simp [eventCount]
  sound t _ U εDen hε _ _ hgt := by
    have hn : ¬ witCount witLen ver t ≤ U := by nlinarith
    have : (fun _ : Transcript 0 => ∃ _ : Transcript 0, decide (witCount witLen ver t ≤ U) = true) =
        fun _ => False := funext fun _ => propext (iff_false_intro (by simp [hn]))
    rw [this]; simp [eventCount]

/-- Zero-error `ApproxUpperBoundAM` instance for a full unconstrained witness space
`W_t = {0, 1}^{witLen |t|}` (`N(t) = 2^{witLen |t|}`). -/
def approxUpperBound_full {witLen : Nat → Nat} (GoodCtx : List Bool → Prop)
    (hℓ : Counts (id : List Bool → List Bool) (fun t => witLen t.length)) :
    ApproxUpperBoundAM witLen (fun _ _ => true) GoodCtx where
  coins _ _ := 0
  proof _ _ := 0
  check t U _ _ _ := decide (2 ^ witLen t.length ≤ U)
  coins_counts := Counts.constant _ 0
  proof_counts := Counts.constant _ 0
  check_tests := by
    let src := upperBoundWord (witLen := witLen) (coins := fun _ _ => 0) (proof := fun _ _ => 0)
    obtain ⟨ht, h1⟩ := read_frame (s := src) (w := fun a => a.1.val.1)
      (r := fun a => frame (unary a.1.val.2.2) (frame (natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
        (frame (List.ofFn a.2.1) (List.ofFn a.2.2)))) (Writes.input src)
    obtain ⟨_, h2⟩ := read_frame (s := src) (w := fun a => unary a.1.val.2.2)
      (r := fun a => frame (natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
        (frame (List.ofFn a.2.1) (List.ofFn a.2.2))) h1
    obtain ⟨hU, _⟩ := read_frame (s := src)
      (w := fun a => natLowBits (witLen a.1.val.1.length + 1) a.1.val.2.1)
      (r := fun a => frame (List.ofFn a.2.1) (List.ofFn a.2.2)) h2
    have hℓ' := hℓ.pull (fun a : UpperBoundInput witLen (fun _ _ => 0) (fun _ _ => 0) => a.1.val.1) ht
    refine lowBits_le (two_pow_writer (hℓ'.add (Counts.constant src 1)) hℓ') hU
      (fun a => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      (fun a => a.1.property.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  complete t _ U _ _ _ _ hle := by
    have hc : witCount witLen (fun _ _ => true) t = 2 ^ witLen t.length := by
      simp [witCount, eventCount, Transcript]
    rw [hc] at hle
    have : (fun _ : Transcript 0 => ¬ ∃ _ : Transcript 0, decide (2 ^ witLen t.length ≤ U) = true) =
        fun _ => False := funext fun _ => propext (iff_false_intro (by simp [hle]))
    rw [this]; simp [eventCount]
  sound t _ U εDen _ _ _ hgt := by
    have hc : witCount witLen (fun _ _ => true) t = 2 ^ witLen t.length := by
      simp [witCount, eventCount, Transcript]
    rw [hc] at hgt
    have hn : ¬ 2 ^ witLen t.length ≤ U := by nlinarith
    have : (fun _ : Transcript 0 => ∃ _ : Transcript 0, decide (2 ^ witLen t.length ≤ U) = true) =
        fun _ => False := funext fun _ => propext (iff_false_intro (by simp [hn]))
    rw [this]; simp [eventCount]

/-- Complement-set GS86 upper bound: on a dense context where `|{0,1}^ℓ \ W_t| ≥ 2^ℓ - U`
vs `(εDen + 1) * |{0,1}^ℓ \ W_t| < εDen * (2^ℓ - U)`, running GS86 on `fun w => !ver t w`
certifies `N(t) ≤ U` with error `≤ 1 / δInv`. -/
theorem gs86_complement_upper {ℓ εDen δInv U : Nat} (hε : 1 ≤ εDen) (hU : U ≤ 2 ^ ℓ)
    (mem : Transcript ℓ → Bool) :
    let cnt := eventCount (Transcript ℓ) (fun w => mem w = true)
    (cnt ≤ U →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ¬ ∃ y, gs86Check ℓ εDen δInv (2 ^ ℓ - U) (fun w => !mem w) r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) ∧
    ((εDen + 1) * (2 ^ ℓ - cnt) < εDen * (2 ^ ℓ - U) →
      δInv * eventCount (Transcript (gs86Coins ℓ εDen δInv))
        (fun r => ∃ y, gs86Check ℓ εDen δInv (2 ^ ℓ - U) (fun w => !mem w) r y = true) ≤
        Fintype.card (Transcript (gs86Coins ℓ εDen δInv))) := by
  intro cnt
  have hcomp : eventCount (Transcript ℓ) (fun w => (!mem w) = true) = 2 ^ ℓ - cnt := by
    have h1 := eventCount_compl (fun w : Transcript ℓ => mem w = true)
    have h2 : eventCount (Transcript ℓ) (fun w => (!mem w) = true) =
        eventCount (Transcript ℓ) (fun w => ¬ mem w = true) :=
      congrArg (eventCount _) (funext fun w => by cases mem w <;> simp)
    have hc : Fintype.card (Transcript ℓ) = 2 ^ ℓ := by simp [Transcript]
    omega
  have hg := gs86Check_correct (M := 2 ^ ℓ - U) (δInv := δInv) hε (fun w => !mem w)
  rw [hcomp] at hg
  exact ⟨fun h => hg.1 (by omega), fun h => hg.2 h⟩

end ApproxUpperBound

end NPOracle.LocalCert
