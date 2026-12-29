import Theoretical.Inverse.SignRepair.MeanDefect

/-! # Norm bounds for one signed averaging step -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem half_norm (B : Square d) : ‖(1/2:ℂ) • B‖ = ‖B‖/2 := by
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  ring

theorem half_le (hb : ‖B‖ ≤ δ) (hc : ‖C‖ ≤ δ) : ‖(1/2:ℂ) • (B+C)‖ ≤ δ := by
  rw [half_norm]
  linarith [norm_add_le B C]

theorem mean_le (ha : Symmetry 1 A) (hb : Symmetry 1 B) (s : Bool) :
    ‖mean s A B‖ ≤ 1 :=
  half_le (sign_norm hb) (sign_norm (twist_sign s ha hb))

theorem noise_le (ha : Symmetry 1 A) (h : ‖residual s A B‖ ≤ δ) :
    ‖noise s A B‖ ≤ δ/2 := by
  have he : B - twist s A B = residual s B A * A := by
    rw [twist,residual,Matrix.sub_mul,Matrix.mul_assoc B A,ha.square,Matrix.mul_one,Matrix.smul_mul]
  rw [noise,he,half_norm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [residual_symm] at h
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (sign_norm ha)).trans h)

theorem average_deficit (ha : Symmetry 1 A) (hb : Symmetry 1 B)
    (h : ‖residual s A B‖ ≤ δ) : ‖mean s A B * mean s A B - 1‖ ≤ (δ/2)^2 := by
  have he := noise_le ha h
  rw [mean_square ha hb,norm_neg,pow_two]
  exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) he)

theorem conjugate_residual (ha : Symmetry 1 A) (s t u : Bool) (B C : Square d) :
    ‖residual u (twist s A B) (twist t A C)‖ ≤ ‖residual u B C‖ := by
  rw [twist_residual ha,norm_smul,norm_mul,phase_norm,phase_norm,one_mul,one_mul]
  have hn := sign_norm ha
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)))

theorem mean_residual (ha : Symmetry 1 A) {u : Bool} (hb : ‖residual s A B‖ ≤ δ)
    (hc : ‖residual t A C‖ ≤ δ) (h : ‖residual u B C‖ ≤ δ) :
    ‖residual u (mean s A B) (mean t A C)‖ ≤ δ + 2*(δ/2)^2 := by
  have hr := half_le h ((conjugate_residual ha s t u B C).trans h)
  rw [← split_residual s t u A] at hr
  have hd := residual_bound u (noise s A B) (noise t A C)
  have hm := mul_le_mul (noise_le ha hb) (noise_le ha hc)
    (norm_nonneg _) ((norm_nonneg _).trans (noise_le ha hb))
  have hh := norm_sub_le (residual u (mean s A B) (mean t A C) +
    residual u (noise s A B) (noise t A C)) (residual u (noise s A B) (noise t A C))
  rw [add_sub_cancel_right] at hh
  linarith

end BoundaryDomains.Pauli
