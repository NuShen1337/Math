import Theoretical.Inverse.Moving.DriftGap

/-! # A two-sided tangent estimate that keeps the factor at the origin -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem power_ratio_lower (hr : 0 < r) (hw : 0 < w) :
    L.δ * (1-r/w) ≤ w^L.δ/r^L.δ-1 := by
  have hp := Real.log_le_sub_one_of_pos (div_pos hr hw)
  rw [Real.log_div hr.ne' hw.ne'] at hp
  have hu := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hw hr) L.δ)
  rw [Real.log_rpow (div_pos hw hr),Real.log_div hw.ne' hr.ne',
    Real.div_rpow hw.le hr.le] at hu
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-r/w ≤ log w-log r) L.delta_pos.le).trans hu

theorem power_error (hr : 0 < r) (hw : 0 < w) :
    (L.δ*r^(L.δ-1)*(w-r) - (w^L.δ-r^L.δ))*w ≤
      L.δ*r^(L.δ-1)*(w-r)^2 := by
  have h := L.power_ratio_lower hr hw
  have hu := (le_div_iff₀ (Real.rpow_pos_of_pos hr L.δ)).mp
    (show L.δ*(1-r/w)+1 ≤ w^L.δ/r^L.δ by linarith)
  have he := mul_le_mul_of_nonneg_right hu hw.le
  rw [Real.rpow_sub_one hr.ne']
  field_simp at he ⊢
  nlinarith [mul_le_mul_of_nonneg_left he hr.le]

theorem tangent_error (ht : t ≤ 1) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    (w-r-(L.gap t w-L.gap t r)/L.drift t r)*w^2 ≤
      L.a/(L.a-L.c*L.γ)*(w-r)^2 := by
  have hb := sub_pos.mpr L.c_gamma
  have ha := L.a_pos
  rcases hw.1.eq_or_lt with he|hw'
  · rw [← he]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have hd := L.drift_positive ht hr
  have h := mul_le_mul_of_nonneg_left (L.power_error hr.1 hw') ha.le
  have hk : L.a * L.δ * r^(L.δ-1) ≤ L.a/(L.a-L.c*L.γ)*L.drift t r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb,drift]
    have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2
      (sub_nonpos.mpr L.delta_lt.le)
    have h₂ := mul_le_mul_of_nonneg_left (ht.trans h₁) (mul_nonneg ha.le L.c_pos.le)
    have he := congrArg (fun z => L.a*L.c*r^(L.δ-1)*z) L.gamma_delta
    linarith only [he,h₂]
  have hn : (w-r-(L.gap t w-L.gap t r)/L.drift t r)*w ≤
      L.a/(L.a-L.c*L.γ)*(w-r)^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hd.ne']
    unfold gap
    have hu := mul_le_mul_of_nonneg_right hk (sq_nonneg (w-r))
    unfold drift at *
    linarith only [hu,h]
  rw [sq w,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn hw.1).trans
    (mul_le_of_le_one_right (by positivity) hw.2)

end BoundaryDomains.Clock.Curve
