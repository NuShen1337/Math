import Theoretical.Inverse.GaussianResidues.GaussianPeriod

/-! # Only multiples of the period contribute to the binomial expansion -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial RootTable

variable {q n k s l p m : ℕ} {K : Type} [Field K] [Fintype K]

theorem period_coefficient {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z s) (hs : 0 < s) (n k : ℕ) :
    (∏ i ∈ range (n*s), (X-C (z^i))).coeff (k*s) =
      (-1)^(n-k) * (n.choose k:R) := by
  rw [gaussian_blocks hz hs]
  have he : ((X:R[X])^s - 1)^n = expand R s ((X+C (-1))^n) := by
    rw [map_pow,map_add,expand_X,expand_C,map_neg,map_one,sub_eq_add_neg]
  rw [he,coeff_expand_mul hs,coeff_X_add_C_pow]

end BoundaryDomains.Phase
