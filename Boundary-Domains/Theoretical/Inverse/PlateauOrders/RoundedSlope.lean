import Theoretical.Inverse.PlateauOrders.RetainedBlocks

/-! # The floor allocation and the quadratic loss at positive slope -/

noncomputable section
namespace BoundaryDomains.Plateau

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real

variable {e g x : ℝ}

theorem rounded_slope (he : 0 < e) (hg : 0 < g) (hx : 0 < x) (hu : x ≤ 1/2)
    (hv : x ≤ e) {k m : ℕ} (hk : k = ⌈1/x^2⌉₊)
    (hm : m = ⌊(k:ℝ)*(x-x^2)/e⌋₊) :
    0 < k ∧ m ≤ k ∧ (m:ℝ)/k*e + x^2 ≤ x ∧
      g/e*x - (g/e+g)*x^2 ≤ (m:ℝ)/k*g ∧ log (k:ℝ) ≤ 3*log (1/x) := by
  have hX : 0 < x^2 := by positivity
  have hlow : 1/x^2 ≤ (k:ℝ) := hk.symm ▸ Nat.le_ceil _
  have hhigh : (k:ℝ) < 1/x^2+1 := hk.symm ▸ Nat.ceil_lt_add_one (by positivity)
  have kp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hlow
  have hp : 0 ≤ x-x^2 := by nlinarith
  have h₁ : (m:ℝ) ≤ k*(x-x^2)/e := hm.symm ▸ Nat.floor_le (by positivity)
  have h₂ : k*(x-x^2)/e < m+1 := hm.symm ▸ Nat.lt_floor_add_one _
  have h₃ := (le_div_iff₀ he).mp h₁
  refine ⟨by exact_mod_cast kp,?_,?_,?_,?_⟩
  · have hd := mul_le_mul_of_nonneg_left (show x-x^2 ≤ e by nlinarith) kp.le
    exact_mod_cast le_of_mul_le_mul_right (h₃.trans hd) he
  · rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ kp,mul_comm (x-x^2)]
    exact h₃
  · have hc := (div_le_iff₀ hX).mp hlow
    have hl : (x-x^2)/e-x^2 ≤ (m:ℝ)/k := by
      rw [le_div_iff₀ kp,sub_mul,div_mul_eq_mul_div,mul_comm (x-x^2)]
      linarith only [hc,h₂]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl hg.le)
    ring
  · have hc : (k:ℝ) ≤ (1/x)^3 := by
      refine hhigh.le.trans ?_
      rw [div_pow,one_pow]
      field_simp
      nlinarith [mul_nonneg hX.le (show 0 ≤ 1/2-x by linarith)]
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log kp hc

end BoundaryDomains.Plateau
