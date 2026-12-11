import Mathlib.Analysis.Real.Sqrt
import Theoretical.Quantum.CoherentModel
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace NPOracle

section Ensemble

variable {Ω Basis : Type} [Fintype Ω] [Fintype Basis]

/-- In a fixed conditional sample space, the address weights are fixed before
the query. The estimate averages over addresses instead of union-bounding them. -/
theorem conditional_address_mass
    (prior : Ω → ℝ) (p : Basis → ℝ) (bad : Ω → Basis → Prop) (ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (he : ∀ i, ∑ z, prior z * (@ite ℝ (bad z i) (Classical.propDecidable _) 1 0) ≤ ε) :
    ∑ z, prior z * (∑ i, p i * (@ite ℝ (bad z i) (Classical.propDecidable _) 1 0)) ≤ ε := by
  classical
  calc
    _ = ∑ i, p i * (∑ z, prior z * (if bad z i then 1 else 0)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ ∑ i, p i * ε := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (hp i))
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Weighted Cauchy--Schwarz for the mass-to-amplitude step of the hybrid. -/
theorem mean_sqrt_le_sqrt_mean (prior mass : Ω → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (hsum : ∑ z, prior z = 1) (hm : ∀ z, 0 ≤ mass z) :
    ∑ z, prior z * Real.sqrt (mass z) ≤ Real.sqrt (∑ z, prior z * mass z) := by
  let mean := ∑ z, prior z * Real.sqrt (mass z)
  have h₀ : 0 ≤ mean := Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (Real.sqrt_nonneg _)
  have hvar : 0 ≤ ∑ z, prior z * (Real.sqrt (mass z) - mean) ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)
  have he : ∑ z, prior z * (Real.sqrt (mass z) - mean) ^ 2 =
      (∑ z, prior z * mass z) - mean ^ 2 := by
    calc
      _ = ∑ z, (prior z * mass z - 2 * mean * (prior z * Real.sqrt (mass z)) +
          mean ^ 2 * prior z) := by
        apply Finset.sum_congr rfl
        intro z _
        calc
          _ = prior z * (Real.sqrt (mass z)) ^ 2 -
              2 * mean * (prior z * Real.sqrt (mass z)) + mean ^ 2 * prior z := by ring
          _ = _ := by rw [Real.sq_sqrt (hm z)]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
        change (∑ z, prior z * mass z) - 2 * mean * mean + mean ^ 2 * 1 = _
        ring
  rw [he] at hvar
  have hs : 0 ≤ ∑ z, prior z * mass z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (hm z)
  nlinarith only [h₀, hvar, Real.sq_sqrt hs, Real.sqrt_nonneg (∑ z, prior z * mass z)]

end Ensemble

section PrefixHybrid

variable {Ω E : Type} [Fintype Ω] [PseudoMetricSpace E]

/-- Each perturbation in the telescoping estimate is applied to the original prestate. -/
theorem original_prefix_hybrid (original simulate : Nat → Ω → E → E) (start : Ω → E)
    (prior : Ω → ℝ) (prior_nonneg : ∀ z, 0 ≤ prior z)
    (error : Nat → ℝ)
    (contract : ∀ k z a b, dist (simulate k z a) (simulate k z b) ≤ dist a b)
    (localError : ∀ k, ∑ z, prior z * dist
      (original k z (runPrefix original start k z))
      (simulate k z (runPrefix original start k z)) ≤ error k)
    (stages : Nat) :
    ∑ z, prior z * dist (runPrefix original start stages z) (runPrefix simulate start stages z)
      ≤ ∑ k ∈ Finset.range stages, error k := by
  induction stages with
  | zero => simp [runPrefix]
  | succ k ih =>
    let before (z : Ω) := runPrefix original start k z
    let other (z : Ω) := runPrefix simulate start k z
    rw [Finset.sum_range_succ]
    calc
      _ ≤ ∑ z, prior z * (dist (original k z (before z)) (simulate k z (before z)) +
          dist (before z) (other z)) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (prior_nonneg z)
        change dist (original k z (before z)) (simulate k z (other z)) ≤ _
        exact (dist_triangle _ (simulate k z (before z)) _).trans
          (add_le_add_right (contract k z (before z) (other z)) _)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact (add_le_add (localError k) ih).trans (le_of_eq (add_comm _ _))

end PrefixHybrid

end NPOracle
