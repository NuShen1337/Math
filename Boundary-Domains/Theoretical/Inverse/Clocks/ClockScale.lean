import Theoretical.Inverse.Clocks.ClockOrder

/-! # Uniform control on the coefficient of the clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem scale_bounds (hq : 0 < q) (hp : q < p) :
    1 < (p:ℝ)/q ∧ 0 < scale p q ∧ scale p q ≤ 1/4 := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hg : 1 < (p:ℝ)/q := (one_lt_div (by positivity : 0 < (q:ℝ))).mpr
    (by exact_mod_cast hp)
  let b := stepSize p
  have hb : 0 < b := (clock_constants hq hp.le).1
  have hu : b ≤ 1/32 := (clock_constants hq hp.le).2.1
  have ha : 0 < 1-b := by linarith
  have hbp : (p:ℝ) * b = 1/32 := by
    have ht : 0 < (p:ℝ) := by exact_mod_cast hq.trans hp
    unfold b stepSize
    field_simp
  have hlow : 31/32 ≤ (1-b)^((p:ℝ)/q) := by
    have h1 := one_add_mul_le_pow (by linarith : -2 ≤ -b) p
    have h2 := Real.rpow_le_rpow_of_exponent_ge ha (by linarith : 1-b ≤ 1)
      (div_le_self (Nat.cast_nonneg p) hh)
    rw [Real.rpow_natCast] at h2
    rw [← sub_eq_add_neg] at h1
    linarith
  change _ ∧ 0 < 3*b*(1-b)^(-((p:ℝ)/q)) ∧ 3*b*(1-b)^(-((p:ℝ)/q)) ≤ 1/4
  rw [Real.rpow_neg ha.le,← div_eq_mul_inv]
  exact ⟨hg,by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end BoundaryDomains.Clock
