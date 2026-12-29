import Theoretical.Inverse.PredualNorm.AbsoluteCut

/-! # Approximate polar formula with the same error on both products -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem polar_approximation {A : R} (ha : 0 ≤ A) (h : A*A = star X*X) (n : ℕ) :
    ∃ U : R, ‖U‖ ≤ 1 ∧ ‖X-U*A‖ ≤ cutLevel n ∧ ‖A-star U*X‖ ≤ cutLevel n := by
  refine ⟨X*cutInverse A n,polar_cut ha h n,?_,?_⟩
  · rw [mul_assoc,cutInverse_right ha]
    have he := absolute_product_norm ha h (1-softCut A n)
    rw [mul_sub,mul_one,mul_sub,mul_one] at he
    rw [he]
    exact softCut_residual ha n
  have hi : star (cutInverse A n) = cutInverse A n := IsSelfAdjoint.cfc
  rw [star_mul,hi,mul_assoc,← h,← mul_assoc,cutInverse_right ha]
  have hc : softCut A n * A = A * softCut A n := by
    conv_lhs => rw [← cutInverse_left ha,mul_assoc,cutInverse_right ha]
  rw [hc]
  exact softCut_residual ha n

end BoundaryDomains.Tracial
