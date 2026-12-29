import Theoretical.Foundations.Correction.CliqueIndependence
import Statement.Foundations.Correction.CorrectionData

/-! # The total rank bound in a fixed positive window -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

open Module

theorem general_cap [Fintype I] {P : Table I d} (hz : 0 ≤ z)
    (hc : Fintype.card I * z < 1) (hp : Fits F (fun i j => i ≠ j) z P) : totalRank P ≤ d := by
  let R (i : I) := LinearMap.range (P i).mulVecLin
  let f : ((i : I) → R i) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x => ∑ i, (x i).val
      map_add' := by simp [sum_add_distrib]
      map_smul' := by simp [smul_sum] }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    let x : I → EuclideanSpace ℂ (Fin d) := fun i => WithLp.toLp 2 (y i).val
    have hx (i) : toEuclideanLin (P i) (x i) = x i := by
      obtain ⟨w,hw⟩ := (y i).property
      unfold x
      rw [← hw,Matrix.mulVecLin_apply]
      change WithLp.toLp 2 ((P i) *ᵥ ((P i) *ᵥ w)) = _
      rw [mulVec_mulVec,(hp.proj i).idem]
    have hs : (∑ i, x i) = 0 := by
      change (∑ i, (y i).val) = 0 at hy
      unfold x
      rw [← WithLp.toLp_sum,hy]
      rfl
    funext i
    exact Subtype.ext (congrArg WithLp.ofLp (direct_sum hz hc hp x hx hs i))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype,Module.finrank_pi,Fintype.card_fin] at hl
  exact hl

end BoundaryDomains.Correction
