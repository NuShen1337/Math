import Theoretical.Inverse.Clocks.ClockScale

/-! # The two numerical inequalities for the clock coefficients -/

noncomputable section
namespace BoundaryDomains.Clock

open Filter Asymptotics
open scoped Topology

variable {p q : ℕ} {γ b C x y : ℝ}

theorem scale_product (hq : 0 < q) (hp : q < p) :
    31/32 ≤ (1-stepSize p)^p ∧
    (1-stepSize p)^p ≤ (1-stepSize p)^((p:ℝ)/q) ∧
    scale p q * ((p:ℝ)/q) < 1/4 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 0 < (p:ℝ) := by exact_mod_cast hq.trans hp
  let b := stepSize p
  have hb : 0 < b := (clock_constants hq hp.le).1
  have hs : b ≤ 1/32 := (clock_constants hq hp.le).2.1
  have ha : 0 < 1-b := by linarith
  have hbp : (p:ℝ)*b = 1/32 := by unfold b stepSize; field_simp
  have hl : 31/32 ≤ (1-b)^p := by
    have he := one_add_mul_le_pow (by linarith : -2 ≤ -b) p
    rw [← sub_eq_add_neg] at he
    linarith
  have hg := div_le_self ht.le hq'
  have hu := Real.rpow_le_rpow_of_exponent_ge ha (by linarith : 1-b ≤ 1) hg
  rw [Real.rpow_natCast] at hu
  refine ⟨hl,hu,?_⟩
  change 3*b*(1-b)^(-((p:ℝ)/q)) * ((p:ℝ)/q) < _
  rw [Real.rpow_neg ha.le,← div_eq_mul_inv,div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left hg hb.le]

end BoundaryDomains.Clock
