import Statement.Inverse.SignRepair.SignData
import Theoretical.Inverse.Estimates.GaugePolar

/-! # Elementary inequalities for self-adjoint involutions -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem phase_false : phase false = 1 :=
  rfl

theorem phase_true : phase true = -1 :=
  rfl

theorem phase_square (s : Bool) : phase s * phase s = 1 := by
  cases s <;> simp [phase]

theorem phase_norm (s : Bool) : ‖phase s‖ = 1 := by
  cases s <;> simp [phase]

theorem phase_star (s : Bool) : star (phase s) = phase s := by
  cases s <;> simp [phase]

theorem sign_of_square (h : Aᴴ = A) (he : A*A = 1) : Symmetry 1 A :=
  ⟨projection_one d,h,Matrix.one_mul _,Matrix.mul_one _,he⟩

theorem sign_unit (h : Symmetry 1 A) : A ∈ unitary (Square d) := by
  exact ⟨by change Aᴴ*A=1;rw [h.hermitian,h.square],
    by change A*Aᴴ=1;rw [h.hermitian,h.square]⟩

theorem sign_norm (h : Symmetry 1 A) : ‖A‖ ≤ 1 :=
  Gauge.unitary_bound ⟨A,sign_unit h⟩

theorem signed_reverse (h : A*B = phase s • (B*A)) : B*A = phase s • (A*B) := by
  rw [h,smul_smul,phase_square,one_smul]

theorem residual_symm (s : Bool) (A B : Square d) :
    ‖residual s A B‖ = ‖residual s B A‖ := by
  cases s
  · simp only [residual,phase_false,one_smul,norm_sub_rev (A*B)]
  · simp [residual,phase,add_comm]

theorem residual_bound (s : Bool) (A B : Square d) :
    ‖residual s A B‖ ≤ 2*‖A‖*‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,phase_norm,one_mul]
  linarith [norm_mul_le A B,norm_mul_le B A]

theorem mul_control (h' : ‖B‖ ≤ 1) (g : ‖C‖ ≤ 1) :
    ‖A*B-C*D‖ ≤ ‖A-C‖ + ‖B-D‖ := by
  rw [show A*B-C*D = (A-C)*B + C*(B-D) by rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h'))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) g)))

end BoundaryDomains.Pauli
