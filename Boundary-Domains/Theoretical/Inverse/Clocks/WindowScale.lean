import Theoretical.Inverse.Clocks.ClockScale

/-! # An explicit range of tolerances in the crossing estimate -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem crossing_scale {t : ℝ} (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1)
    (ht : 0 < t) (hw : t ≤ b*(1/4:ℝ)^γ) :
    let α := 1 - γ⁻¹
    ∃ u : ℝ, 0 < u ∧ t = b*u^γ ∧ t ≤ u ∧ 2*u ≤ 1-t ∧
      u^(1-γ) = b^α * t^(-α) := by
  have hg' : 0 < γ := by linarith
  let u := (t/b)^(γ⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have he : u^γ = t/b := Real.rpow_inv_rpow (by positivity) hg'.ne'
  have ht' : t = b*u^γ := by rw [he,mul_div_cancel₀ _ hb.ne']
  have hu' : u ≤ 1/4 :=
    (Real.rpow_inv_le_iff_of_pos (by positivity : 0 ≤ t/b) (by norm_num) hg').mpr
      ((div_le_iff₀ hb).mpr (by rwa [mul_comm]))
  have hy : u^γ ≤ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hu (by linarith) hg.le
  have htu : t ≤ u := ht'.trans_le ((mul_le_of_le_one_left (by positivity) hb').trans hy)
  refine ⟨u,hu,ht',htu,by linarith,?_⟩
  dsimp [u]
  rw [← Real.rpow_mul (by positivity : 0 ≤ t/b),
    show γ⁻¹ * (1-γ) = -(1-γ⁻¹) by field_simp; ring,
    Real.div_rpow ht.le hb.le,Real.rpow_neg hb.le, div_inv_eq_mul,mul_comm]

theorem count_to_log (hd : 0 < d) {x : ℝ} (h : x ≤ (Nat.log 2 d : ℝ)) :
    x * Real.log 2 ≤ Real.log d := by
  have hn : (2:ℝ)^(Nat.log 2 d) ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hs := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hs
  exact (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num))).trans hs

end BoundaryDomains.Clock
