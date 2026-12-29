import Theoretical.Inverse.Repair.Synthesis
import Theoretical.Inverse.Estimates.GaugePolar

/-! # A polar factor that also controls the movement of each range -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

open Forms

theorem polar_columns (Y : Square d) :
    ∃ (U : Frame d) (B R : Square d), U.val * B = Y ∧ B * B = Yᴴ * Y ∧
      ‖R‖ ≤ 1 ∧ Y - U.val = U.val * R * (Yᴴ*Y - 1) := by
  have h := posSemidef_conjTranspose_mul_self Y
  let V := h.1.eigenvectorUnitary
  let a := h.1.eigenvalues
  let C := resolve V (fun i => Real.sqrt (a i))
  let R := resolve V (fun i => (Real.sqrt (a i)+1)⁻¹)
  have he : Yᴴ*Y = resolve V a := h.1.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := h.eigenvalues_nonneg
  have hc : C*C = Yᴴ*Y := by
    rw [he]
    unfold C
    rw [resolve_mul]
    simp only [Real.mul_self_sqrt (ha _)]
  have ht : Cᴴ*C = Yᴴ*Y := by rw [show Cᴴ = C from resolve_star _ _,hc]
  obtain ⟨U,-,hu⟩ := Alignment.align (F := .complex) (fun _ _ => trivial)
    (fun _ _ => trivial) ht
  have hr : R * (Yᴴ*Y - 1) = C - 1 := by
    unfold R C
    rw [he,← resolve_one V,resolve_sub,resolve_mul,resolve_sub]
    congr 1
    funext i
    rw [mul_comm,← div_eq_mul_inv,div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (ha i)]
  refine ⟨U,C,R,hu,hc,Gauge.inverse_bound _ _,?_⟩
  rw [Matrix.mul_assoc,hr,Matrix.mul_sub,hu,Matrix.mul_one]

theorem lift_move (h : ∀ i, IsProjection (P i)) {R : Square (11*d)}
    (hr : ‖R‖ ≤ 1) (hu : synth P - V₀.val = V₀.val * R * ((synth P)ᴴ * synth P - 1))
    (i : Axis) :
    ‖standard d 0 * P i - V₀.val * liftAxis P i‖ ≤
      ‖((synth P)ᴴ * synth P - 1) * liftAxis P i‖ := by
  have ht : ‖V₀.val * R‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Gauge.unitary_bound _)).trans hr)
  rw [← synth_lift h,← Matrix.sub_mul,hu,Matrix.mul_assoc]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

end BoundaryDomains.Compiler
