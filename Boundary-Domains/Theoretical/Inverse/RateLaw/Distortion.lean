import Theoretical.Inverse.RateLaw.DepthPower

/-! # Uniform control under multiplication of a tolerance by a positive constant -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem gauge_scale (u : Bool) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, gauge u t ≤ A*gauge u (c*t) := by
  cases u
  · refine ⟨c,hc,?_⟩
    filter_upwards [Joint.positive] with t ht
    change 1/t ≤ c*(1/(c*t))
    exact le_of_eq (by field_simp)
  · refine ⟨1 + |Real.log c|,by positivity,?_⟩
    filter_upwards [Joint.positive,(Joint.scale_window hc).eventually (gauge_large true)]
      with t ht he
    change 1 ≤ Real.log (1/(c*t)) at he
    change Real.log (1/t) ≤ _*Real.log (1/(c*t))
    have hl : 1/t = c*(1/(c*t)) := by field_simp
    rw [hl,Real.log_mul hc.ne' (by positivity)]
    linarith [le_abs_self (Real.log c),mul_le_mul_of_nonneg_left he (abs_nonneg (Real.log c))]

theorem size_scale (u : Bool) (hx : 0 < x) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, size u x t ≤ A*size u x (c*t) := by
  obtain ⟨A,hA,hs⟩ := gauge_scale u hc
  refine ⟨A^x,by positivity,?_⟩
  filter_upwards [hs,gauge_large u,(Joint.scale_window hc).eventually (gauge_large u)]
    with t ht h₁ h₂
  have he := Real.rpow_le_rpow (zero_le_one.trans h₁) ht hx.le
  rw [Real.mul_rpow hA.le (zero_le_one.trans h₂)] at he
  exact he

theorem size_divide (u : Bool) (hx : 0 < x) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, size u x (t/c) ≤ A*size u x t := by
  obtain ⟨A,hA,hs⟩ := size_scale u hx hc
  refine ⟨A,hA,?_⟩
  filter_upwards [(Joint.divide_window hc).eventually hs] with t ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using ht

end BoundaryDomains.Rates
