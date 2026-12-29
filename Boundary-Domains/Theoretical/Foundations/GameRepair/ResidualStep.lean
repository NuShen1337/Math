import Theoretical.Foundations.GameRepair.ImageStep
import Theoretical.Foundations.Padded.PeelRadius

/-! # Testing subsequent edges and preserving the original span -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem ImageOf.next (hp : ImageOf B P Q z) (ha : ImageOf B A R z)
    (hb : IsProjection B) (hP : IsProjection P) (hz : 0 ≤ z) (hu : z < 1)
    (h : ‖P*A‖ ≤ z) : ‖Q*R‖ ≤ z/(1-z) := by
  obtain ⟨U,h₁,h₂,h₃⟩ := hp.lift
  obtain ⟨V,h₄,h₅,h₆⟩ := ha.lift
  have ht : ‖(1-(1-B))*P‖ ≤ z := by rw [sub_sub_cancel]; exact hp.defect
  have hr : ‖(1-(1-B))*A‖ ≤ z := by rw [sub_sub_cancel]; exact ha.defect
  rw [← next_window hz hu]
  exact corner_cross (Residual.complement hb) hP ht hr hu h h₁ h₄ h₂ h₅ hp.proj h₃ h₆

theorem ImageOf.killed (hx : ImageOf B P Q z) (hb : A*B = 0) (hp : A*P = 0) :
    A*Q = 0 := by
  obtain ⟨U,hs,he,-⟩ := hx.lift
  rw [← he,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hb,sub_zero]
  conv_lhs => rhs; rw [← hs]
  rw [← Matrix.mul_assoc,hp,Matrix.zero_mul]

end BoundaryDomains.Saturation
