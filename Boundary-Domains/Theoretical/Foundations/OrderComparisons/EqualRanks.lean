import Theoretical.Foundations.OrderComparisons.RangeKernels

/-! # Exact intersection loss for equal-rank projection labels -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem projection_rank_loss (hp : IsProjection P) (hq : IsProjection Q) :
    (P-Q).rank + 2*Module.finrank ℂ ↥(P.mulVecLin.range ⊓ Q.mulVecLin.range) =
      P.rank + Q.rank := by
  have hk := LinearMap.finrank_range_add_finrank_ker (fromRows P Q).mulVecLin
  have ht := LinearMap.finrank_range_add_finrank_ker (P-Q).mulVecLin
  have hr : (fromRows P Q).rank = (fromCols P Q).rank := by
    rw [← rank_conjTranspose,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      hp.hermitian,hq.hermitian]
  rw [Matrix.rank,Matrix.rank,joined_ranges] at hr
  rw [hr,stacked_kernel] at hk
  obtain ⟨hs,hd⟩ := kernel_split hp hq
  rw [hs] at ht
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq P.mulVecLin.range Q.mulVecLin.range
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    (P.mulVecLin.range ⊓ Q.mulVecLin.range) (P.mulVecLin.ker ⊓ Q.mulVecLin.ker)
  rw [hd.eq_bot,finrank_bot,add_zero] at h₂
  simp only [Matrix.rank]
  omega

theorem projection_intersection (hp : IsProjection P) (hq : IsProjection Q)
    (he : P.rank = Q.rank) :
    (P-Q).rank = 2 * (P.rank -
      Module.finrank ℂ ↥(P.mulVecLin.range ⊓ Q.mulVecLin.range)) := by
  have h := projection_rank_loss hp hq
  omega

end BoundaryDomains.OrderAudit
