import Theoretical.Foundations.TangentCoordinates.TransferOffset

/-! # One unitary intertwines every tangent at the same center -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C D : Sq d}

theorem tangent_coordinates (ha : A.PosDef) (hd : IsUnit D) :
    let V := frameRoot A * D * (frameRoot (pull D A))⁻¹
    Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧
      ∀ B, pull V (relativeTangent A B) = relativeTangent (pull D A) (pull D B) := by
  intro V
  have hc := pull_positive hd ha
  have hroot : pull (frameRoot A) 1 = A := by
    rw [pull,Matrix.mul_one,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg
  have hv : Vᴴ * V = 1 := by
    have hp : pull V 1 = 1 := by
      unfold V
      rw [pull_mul,pull_mul,hroot,(sqrt_frame hc).2.2]
    simpa only [pull,Matrix.mul_one] using hp
  refine ⟨hv,mul_eq_one_comm.mp hv,fun B => ?_⟩
  have hinv : (frameRoot A)⁻¹ * V = D * (frameRoot (pull D A))⁻¹ := by
    unfold V
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (sqrt_frame ha).1),
      Matrix.one_mul]
  rw [tangent_offset ha,tangent_offset hc,unitary_offset hv,
    ← pull_mul,hinv,pull_mul]

end BoundaryDomains.Forms
