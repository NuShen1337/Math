import Theoretical.Inverse.SpectralCuts.CutErrors
import Statement.Inverse.PredualMetric.TracePairing

/-! # A contractive truncation of the polar factor -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem absolute_product_norm {A : R} (ha : 0 ≤ A)
    (h : A*A = star X*X) (T : R) : ‖X*T‖ = ‖A*T‖ := by
  have hs : star (X*T)*(X*T) = star (A*T)*(A*T) := by
    rw [star_mul,star_mul,(IsSelfAdjoint.of_nonneg ha).star_eq,
      mul_assoc,mul_assoc,← mul_assoc (star X),← mul_assoc A,h]
  have he := congrArg (fun Z : R => ‖Z‖) hs
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at he
  nlinarith [norm_nonneg (X*T),norm_nonneg (A*T)]

theorem polar_cut {A : R} (ha : 0 ≤ A) (h : A*A = star X*X) (n : ℕ) :
    ‖X * cutInverse A n‖ ≤ 1 := by
  rw [absolute_product_norm ha h,cutInverse_left ha]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (softCut_nonneg ha n)).mpr (softCut_le A n)

end BoundaryDomains.Tracial
