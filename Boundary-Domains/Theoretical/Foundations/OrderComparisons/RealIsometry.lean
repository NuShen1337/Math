import Theoretical.Foundations.OrderComparisons.NormCompression
import Theoretical.Foundations.Tables.Edge

/-! # Realification preserves the operator norm exactly -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem frame_norm (A : Square d) (R : Block ℂ (d+d) d)
    (hR : Rᴴ*R = (2:ℂ) • (1:Square d)) :
    ‖R*A‖^2 = 2*‖A‖^2 ∧ ‖R‖^2 ≤ 2 := by
  have h₂ : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  have hr := l2_opNorm_conjTranspose_mul_self R
  rw [hR,norm_smul,h₂] at hr
  refine ⟨?_,by nlinarith [(projection_one d).norm_le_one]⟩
  rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc Aᴴ,hR,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,norm_smul,
    h₂,l2_opNorm_conjTranspose_mul_self,sq]

theorem realify_norm (A : Square d) : ‖realify A‖ = ‖A‖ := by
  obtain ⟨R,hr,he⟩ := intertwines_realify A
  obtain ⟨h,h'⟩ := frame_norm A R hr
  refine (contractive realify realify_mul realify_star A).antisymm ?_
  have ht := l2_opNorm_mul (realify A) R
  rw [he] at ht
  have hu := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow,h] at hu
  have hv := mul_le_mul_of_nonneg_left h' (sq_nonneg ‖realify A‖)
  exact le_of_sq_le_sq (by nlinarith) (norm_nonneg _)

end BoundaryDomains.OrderAudit
