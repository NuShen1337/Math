import Theoretical.Inverse.Orders.Rate

/-! # The upper increment in the negative power of a decreasing reading -/

noncomputable section
namespace BoundaryDomains.Clock

open Filter Asymptotics
open scoped Topology

variable {p q : ℕ} {γ b C x y : ℝ}

theorem upper_increment (hg : 1 < γ) (hc : 0 < C) (hc' : C < 1)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hu : y < x)
    (h : x-y ≤ C*x^γ) :
    (1-C)*x ≤ y ∧ y^(1-γ)-x^(1-γ) ≤ (γ-1)*C*(1-C)^(-γ) := by
  have hγ : 0 ≤ γ := by linarith
  have hm := Real.rpow_le_rpow_of_exponent_ge hx hx' hg.le
  rw [Real.rpow_one] at hm
  have hlo : (1-C)*x ≤ y := by linarith [mul_le_mul_of_nonneg_left hm hc.le]
  have deriv (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun w : ℝ => w^(1-γ)) ((1-γ)*z^(-γ)) z := by
    simpa only [show 1-γ-1 = -γ by ring] using
      (Real.hasDerivAt_rpow_const (p := 1-γ) (Or.inl hz.ne'))
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => w^(1-γ))
    (fun z : ℝ => (1-γ)*z^(-γ)) hu
    (fun z hz => (deriv z (hy.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => deriv z (hy.trans hz.1))
  have hp : 0 < 1-C := sub_pos.mpr hc'
  have hsp := hy.trans hs.1
  have hpow := Real.rpow_le_rpow (mul_pos hp hx).le (hlo.trans hs.1.le) hγ
  rw [Real.mul_rpow hp.le hx.le] at hpow
  rw [eq_div_iff (sub_pos.mpr hu).ne',Real.rpow_neg hsp.le] at he
  have hr : (s^γ)⁻¹*(x-y) ≤ C*(1-C)^(-γ) := by
    rw [← div_eq_inv_mul,Real.rpow_neg hp.le,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ C*x^γ*(1-C)^γ := mul_le_mul_of_nonneg_right h (by positivity)
      _ = C*((1-C)^γ*x^γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc.le
  exact ⟨hlo,by linarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ γ-1)]⟩

end BoundaryDomains.Clock
