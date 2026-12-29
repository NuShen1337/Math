import Theoretical.Inverse.SignRepair.TwinAverage

/-! # The discarded components enter the new residual quadratically -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem twist_mul (ha : Symmetry 1 A) (s t : Bool) (B C : Square d) :
    twist s A B * twist t A C = (phase s * phase t) • (A*(B*C)*A) := by
  unfold twist
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc (A*B),
    ← Matrix.mul_assoc A (A*C),← Matrix.mul_assoc A A,ha.square,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem twist_residual (ha : Symmetry 1 A) (s t u : Bool) (B C : Square d) :
    residual u (twist s A B) (twist t A C) =
      (phase s * phase t) • (A*residual u B C*A) := by
  rw [residual,twist_mul ha,twist_mul ha,mul_comm (phase t) (phase s),residual,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_comm (phase u)]

theorem mean_mul (s t : Bool) (A B C : Square d) :
    mean s A B * mean t A C + noise s A B * noise t A C =
      (1/2:ℂ) • (B*C + twist s A B * twist t A C) := by
  unfold mean noise
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub]
  module

theorem mean_square (ha : Symmetry 1 A) (hb : Symmetry 1 B) (s : Bool) :
    mean s A B * mean s A B - 1 = -(noise s A B * noise s A B) := by
  have h := mean_mul s s A B B
  rw [hb.square,(twist_sign s ha hb).square,← two_smul ℂ (1 : Square d),smul_smul] at h
  norm_num at h
  conv_lhs => rhs; rw [← h]
  abel

theorem split_residual (s t u : Bool) (A B C : Square d) :
    residual u (mean s A B) (mean t A C) + residual u (noise s A B) (noise t A C) =
      (1/2:ℂ) • (residual u B C + residual u (twist s A B) (twist t A C)) := by
  unfold residual
  rw [sub_add_sub_comm,← smul_add,mean_mul,mean_mul,sub_add_sub_comm (B*C),
    ← smul_add,smul_sub,smul_comm (phase u)]

end BoundaryDomains.Pauli
