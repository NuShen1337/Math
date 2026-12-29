import Theoretical.Foundations.SpectralExample.NonrationalLine

/-! # Rational projection data can produce a nonzero cut with no nonzero rational vector -/

noncomputable section
namespace BoundaryDomains.SpectralExample

open Matrix
open scoped Matrix

variable {x : Fin 4 → ℂ} {r : ℝ}

theorem selected :
    ![(1:ℂ),ratio,0,0] ∈ removed (secondPlane*firstPlane) (3/4) := by
  have h : (5*(leading:ℂ)^2-5*leading+1) = 0 := by exact_mod_cast leading_root.2
  apply Submodule.subset_span
  refine ⟨leading,leading_root.1,?_⟩
  rw [compressed]
  ext i
  fin_cases i <;> norm_num [ratio]
  · ring
  · linear_combination h

theorem removed_line (hx : x ∈ removed (secondPlane*firstPlane) (3/4)) :
    x 1 = ratio*x 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨r,hr,he⟩ := h
    exact line_direction hr he
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2,mul_add]
  | smul c x _ hx => simp [hx.1,hx.2.1,hx.2.2,mul_left_comm]

theorem rational_obstruction :
    ∃ P T : Square 4, IsProjection P ∧ IsProjection T ∧
      (∀ i j, Coeff.rational.admits (P i j)) ∧ (∀ i j, Coeff.rational.admits (T i j)) ∧
      removed (P*T) (3/4) ≠ ⊥ ∧
      ∀ x ∈ removed (P*T) (3/4), (∀ i, Coeff.rational.admits (x i)) → x = 0 := by
  refine ⟨secondPlane,firstPlane,second_projection.1,first_projection.1,
    second_projection.2,first_projection.2,?_,?_⟩
  · intro h
    have hx := selected
    rw [h,Submodule.mem_bot] at hx
    exact one_ne_zero (show (1:ℂ) = 0 from congrFun hx 0)
  intro x hx hq
  obtain ⟨hy,h₂,h₃⟩ := removed_line hx
  have h₀ : x 0 = 0 := by
    by_contra h
    obtain ⟨q,hq'⟩ := hq 0
    obtain ⟨r,hr⟩ := hq 1
    apply slope_irrational (r/q)
    rw [Rat.cast_div,← hq',← hr,hy,mul_div_cancel_right₀ _ h]
  ext i
  fin_cases i <;> simp [hy,h₀,h₂,h₃]

end BoundaryDomains.SpectralExample
