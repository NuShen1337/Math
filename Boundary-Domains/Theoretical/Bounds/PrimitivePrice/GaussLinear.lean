import Theoretical.Bounds.PrimitivePrice.GaussEstimate

/-! # A linear factor contributes the larger of one and its root norm -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem gauss_linear (v : FinitePlace K) (a : K) :
    (X-C a).gaussNorm v.val 1 = max (v a) 1 := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨i,hi⟩ := (X-C a).exists_eq_gaussNorm v.val 1
    rw [hi,one_pow,mul_one]
    rcases i with _|(_|i)
    · simp [FinitePlace.coe_apply]
    · simp [FinitePlace.coe_apply]
    · simp [coeff_X]
  · have h := (X-C a).le_gaussNorm v.val zero_le_one 0
    simp at h
    exact h
  · have h := (X-C a).le_gaussNorm v.val zero_le_one 1
    simp at h
    exact h

theorem gauss_product (v : FinitePlace K) (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, (X-C (f i))).gaussNorm v.val 1 = ∏ i ∈ s, max (v (f i)) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,← C_1,gaussNorm_C,map_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,gaussNorm_mul (nonarch_place v) zero_lt_one,
      gauss_linear,ih]

end BoundaryDomains.Bounds.LogPotential
