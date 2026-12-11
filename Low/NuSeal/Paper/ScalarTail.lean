module

public import Paper.ScalarCorrectness
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA

theorem locate_range (accept : ℤ → Bool) (lo hi : ℤ) (h : lo ≤ hi) :
    lo ≤ locate accept lo hi ∧ locate accept lo hi ≤ hi := by
  rw [locate]
  split
  · dsimp only
    split
    · have p := locate_range accept lo ((lo+hi)/2) (by omega); omega
    · have p := locate_range accept ((lo+hi)/2+1) hi (by omega); omega
  · omega
termination_by (hi-lo).toNat
decreasing_by all_goals omega

private theorem word_bound (w : Word 1089) : |errorValue w| ≤ (47*sigma : Nat) :=
  abs_le.mpr (locate_range _ _ _ (by decide))

theorem small_l1_exact (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits)
    (short : ∀ j, ∑ i, |x j i| ≤ 2334) : batchFailure pk x s = 0 := by
  have bound (a : Nat) (w : Word 1089) (u : Word 1094) :
      |(grid : ℤ)*errorValue w + quantError a u| ≤ 482133606431 := by
    have e := abs_le.mp (word_bound w)
    have v := Nat.mod_lt (grid*a) (by decide : 0 < q)
    dsimp only [quantError]
    split <;> rw [abs_le] <;> constructor <;> norm_num only [q, grid, sigma, Nat.reduceMul, Nat.cast_ofNat] at * <;> omega
  have correct (t : EncryptionTape) : decode x (encrypt pk s t) = some s := by
    apply decode_of_small pk x ok s t
    intro j
    let y := response pk (mask t.1) (fun i => errorValue (t.2.1 i)) + offset s
    let f (i : Row) : ℤ := grid*errorValue (t.2.1 i) + quantError (y i).val (t.2.2 i)
    have k (i) : |f i| ≤ 482133606431 := bound _ _ _
    have dot := Finset.abs_sum_le_sum_abs (fun i : Fin m => x j i * f ⟨i.val, by have := i.isLt; omega⟩) Finset.univ
    have magn : (∑ i : Fin m, |x j i * f ⟨i.val, by have := i.isLt; omega⟩|) ≤
        (∑ i, |x j i|)*482133606431 := by
      rw [Finset.sum_mul]; simp_rw [abs_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k _) (abs_nonneg _)
    have total := abs_add_le (f ⟨m+j.val, by have := j.isLt; omega⟩)
      (-(∑ i : Fin m, x j i * f ⟨i.val, by have := i.isLt; omega⟩))
    rw [abs_neg, ← sub_eq_add_neg] at total
    change 2*|projection (x j) j f| < center
    unfold projection; have := short j; have := k ⟨m+j.val, by have := j.isLt; omega⟩
    change 2*|_| < (2251799814668288 : ℤ); omega
  unfold batchFailure
  simp [correct, indicator]

def coefficient (x : Fin m → ℤ) (j : Fin bits) (i : Row) : ℤ :=
  if h : i.val < m then -x ⟨i.val,h⟩ else if i.val = m+j.val then 1 else 0

theorem project_sum (x : Fin m → ℤ) (j : Fin bits) (f : Row → ℤ) :
    projection x j f = ∑ i, coefficient x j i*f i := by
  rw [Fin.sum_univ_add]
  have left (k : Fin m) : coefficient x j (Fin.castAdd bits k) = -x k := by
    simp [coefficient, k.isLt]
  have right (k : Fin bits) : coefficient x j (Fin.natAdd m k) = if j = k then 1 else 0 := by
    simp [coefficient, Fin.ext_iff, eq_comm]
  simp only [left, right, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, projection]
  change f (Fin.natAdd m j) - ∑ k, x k*f (Fin.castAdd bits k) = _
  ring

private theorem independent_product {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] (g : I → U → ℝ) :
    (mean fun f : I → U => ∏ i, g i (f i)) = ∏ i, mean (g i) := by
  classical
  simp only [mean, ← Fintype.prod_sum, Finset.prod_div_distrib, Fintype.card_fun,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow]

/-- One error word and its own grid word at a fixed mask and public coordinate. -/
def slot (a : Nat) (w : Word 1089) (u : Word 1094) : ℤ :=
  let e := errorValue w
  grid*e + quantError (((a : ℤ)+e : ℤ) : ZMod q).val u

noncomputable def projectedMoment (pk : PublicKey) (x : Secret) (s : Word bits)
    (j : Fin bits) (θ : ℝ) : ℝ :=
  mean fun r : Fin n → Word 1093 => ∏ i : Row, mean fun w : Word 1089 => mean fun u : Word 1094 =>
    Real.exp (θ * (coefficient (x j) j i : ℝ) * slot (linear pk (mask r) i + shift s i) w u)

theorem residual_moment (pk : PublicKey) (x : Secret) (s : Word bits) (j : Fin bits) (θ : ℝ) :
    (mean fun t : EncryptionTape => Real.exp (θ * residual pk x s t j)) = projectedMoment pk x s j θ := by
  have expand (t : EncryptionTape) : residual pk x s t j = ∑ i : Row, coefficient (x j) j i *
      slot (linear pk (mask t.1) i + shift s i) (t.2.1 i) (t.2.2 i) := by
    rw [residual, project_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [slot, response, Pi.add_apply, offset, Int.cast_add, Int.cast_natCast, Nat.cast_add]
    rw [add_right_comm (linear pk (mask t.1) i : ZMod q)]
  simp_rw [expand, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← mul_assoc, Real.exp_sum]
  unfold projectedMoment
  rw [mean_prod]; apply mean_congr; intro r; rw [mean_prod]
  let g (i : Row) (w : Word 1089) (u : Word 1094) :=
    Real.exp (θ*(coefficient (x j) j i : ℝ)*slot (linear pk (mask r) i + shift s i) w u)
  change (mean fun w : Row → Word 1089 => mean fun u : GridTape => ∏ i, g i (w i) (u i)) =
    ∏ i, mean fun w : Word 1089 => mean (g i w)
  have inner (w : Row → Word 1089) := independent_product (fun i => g i (w i))
  simp_rw [inner]
  exact independent_product (fun i w => mean (g i w))

noncomputable def tailBound (pk : PublicKey) (x : Secret) (s : Word bits) (θ : ℝ) : ℝ :=
  ∑ j, (projectedMoment pk x s j θ + projectedMoment pk x s j (-θ)) / Real.exp (θ*center/2)

theorem two_sided_indicator (θ : ℝ) (hθ : 0 < θ) (e : ℤ) : indicator (decide (center ≤ 2*|e|)) ≤
      (Real.exp (θ*(e : ℝ)) + Real.exp (-θ*(e : ℝ))) / Real.exp (θ*center/2) := by
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  by_cases large : center ≤ 2*|e|
  · simp only [large, decide_true, indicator, ite_true, one_mul]
    have h : (center : ℝ) ≤ 2*|(e : ℝ)| := by exact_mod_cast large
    rcases le_total 0 (e : ℝ) with pos | neg
    · rw [abs_of_nonneg pos] at h
      exact (Real.exp_le_exp.mpr ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        ((mul_le_mul_of_nonneg_left h hθ.le).trans_eq (by ring)))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos neg] at h
      exact (Real.exp_le_exp.mpr ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        ((mul_le_mul_of_nonneg_left h hθ.le).trans_eq (by ring)))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · simp [large, indicator, (Real.exp_pos _).le, add_nonneg]

theorem batch_tail (pk : PublicKey) (x : Secret) (ok : LegalKey pk x) (s : Word bits) (θ : ℝ) (hθ : 0 < θ) :
    batchFailure pk x s ≤ tailBound pk x s θ := by
  apply (batch_residual_bound pk x ok s).trans
  apply Finset.sum_le_sum; intro j _
  rw [← residual_moment, ← residual_moment]
  refine (mean_mono fun t : EncryptionTape => two_sided_indicator θ hθ (residual pk x s t j)).trans_eq ?_
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]; ring

end NuSeal.OriginalScalar
