import Theoretical.Inverse.Estimates.GaugeProduct
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # One polar completion for all the local deficits -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q : ℕ} {z δ L M : ℝ} {g : Kind} {X Y : Block ℂ m n}

open Forms

theorem unitary_bound (U : Frame d) : ‖(U : Square d)‖ ≤ 1 := by
  have h := (projection_one d).norm_le_one
  rw [← frame_cancel U,l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg (U : Square d)]

theorem inverse_bound (U : Frame d) (a : Fin d → ℝ) :
    ‖resolve U (fun i => (Real.sqrt (a i)+1)⁻¹)‖ ≤ 1 := by
  unfold resolve
  have h₁ := unitary_bound U
  have h₂ : ‖(U : Square d)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact h₁
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans ?_)
  rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (a i)])

theorem polar_factors (Y : Square d) :
    ∃ (V : Frame d) (R : Square d), ‖R‖ ≤ 1 ∧
      Y - V.val = V.val * (Yᴴ*Y-1) * R := by
  have h := posSemidef_conjTranspose_mul_self Y
  let U := h.1.eigenvectorUnitary
  let a := h.1.eigenvalues
  let B := resolve U (fun i => Real.sqrt (a i))
  let R := resolve U (fun i => (Real.sqrt (a i)+1)⁻¹)
  have he : Yᴴ*Y = resolve U a := h.1.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := h.eigenvalues_nonneg
  have hb : Bᴴ*B = Yᴴ*Y := by
    unfold B
    rw [resolve_star,resolve_mul,he]
    simp only [Real.mul_self_sqrt (ha _)]
  obtain ⟨V,-,hv⟩ := Alignment.align (F := .complex) (fun _ _ => trivial) (fun _ _ => trivial) hb
  have hr : (Yᴴ*Y - 1) * R = B - 1 := by
    unfold R B
    rw [he,← resolve_one U,resolve_sub,resolve_mul,resolve_sub]
    congr 1
    funext i
    rw [← div_eq_mul_inv,div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (ha i)]
  refine ⟨V,R,inverse_bound _ _,?_⟩
  rw [Matrix.mul_assoc,hr,Matrix.mul_sub,hv,Matrix.mul_one]

theorem polar (Y : Square n) :
    ∃ V : Frame n, ∀ (g : Kind) (d : ℕ) (z δ L : ℝ),
      Estimate g d z δ L (Yᴴ*Y-1) → Estimate g d z δ L (Y-V.val) := by
  obtain ⟨V,R,hR,h⟩ := polar_factors Y
  refine ⟨V,?_⟩
  intro g d z δ L he
  rw [h]
  exact (he.mul_left (unitary_bound V)).mul_right hR

end BoundaryDomains.Gauge
