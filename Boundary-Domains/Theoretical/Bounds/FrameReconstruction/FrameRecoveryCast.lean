import Theoretical.Bounds.FrameReconstruction.LaplaceCofactors
import Theoretical.Foundations.Denominators.ClearAdjugate

/-! # Reconstruction by integer arithmetic equals the analytic column projection -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost
open scoped Matrix

variable {d r : ℕ}

theorem reconstructed (W : Block ℤ d r) :
    (reconstruct W).map (Rat.castHom ℂ) = columnProjection (integral W) := by
  have hs : integral Wᵀ = (integral W)ᴴ := by ext; simp [integral]
  have ha : integral (Wᵀ*W).adjugate = ((integral W)ᴴ * integral W).adjugate := by
    rw [← gram_cast]
    exact (Int.castRingHom ℂ).map_adjugate _
  have hd : (((Wᵀ*W).det : ℤ) : ℂ) = ((integral W)ᴴ * integral W).det := by
    rw [← gram_cast]
    exact (Int.castRingHom ℂ).map_det _
  have hm {n : ℕ} (Y : Block ℤ d r) (Z : Block ℤ r n) :
      integral (Y*Z) = integral Y * integral Z := Matrix.map_mul
  have hg : integral (W * (Wᵀ*W).adjugate * Wᵀ) =
      integral W * ((integral W)ᴴ * integral W).adjugate * (integral W)ᴴ := by
    rw [hm,hm,ha,hs]
  rw [columnProjection,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,
    Matrix.smul_mul,← hg,← hd]
  ext i j
  simp [reconstruct,cofactors_adj,expand_det,integral,div_eq_mul_inv,mul_comm]

end BoundaryDomains.Bounds.FrameCode
