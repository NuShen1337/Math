import Statement.Inverse.TracePadding.SpectralTotal

/-! # The linear factor has an expansive inverse on a selected line -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem linear_counter :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ ‖1-μ‖/2 ≤ (1/2:ℝ) ∧
      ‖(1+μ)/2‖^2 = (4/5:ℝ) ∧ 1 < ‖((1+μ)/2)⁻¹‖ ∧
      1 ≤ ‖(1+μ)*(3-μ)/4‖ := by
  let μ : ℂ := ⟨3/5,4/5⟩
  have h₁ : ‖μ‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [μ]
  have h₂ : ‖1-μ‖^2=4/5 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [μ]
  have h₃ : ‖(1+μ)/2‖^2=4/5 := by
    rw [norm_div,div_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [μ]
  have h₄ : ‖(1+μ)*(3-μ)/4‖^2=32/25 := by
    rw [norm_div,div_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [μ]
  refine ⟨μ,by nlinarith [norm_nonneg μ],by nlinarith,h₃,?_,?_⟩
  · have hs : 0 < ‖(1+μ)/2‖ := by nlinarith [norm_nonneg ((1+μ)/2)]
    rw [norm_inv,← one_div,lt_div_iff₀ hs,one_mul]
    nlinarith
  nlinarith [norm_nonneg ((1+μ)*(3-μ)/4)]

end BoundaryDomains.Program
