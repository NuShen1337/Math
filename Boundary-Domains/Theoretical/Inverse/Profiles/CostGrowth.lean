import Theoretical.Inverse.Profiles.ProfileValue

/-! # The capped input grows at most linearly through the cutoff -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem cap_spec (hx : 0 ≤ x) : L.cap x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (rpow_nonneg (div_nonneg hx L.a_pos.le) _),min_le_left _ _⟩

theorem cap_mono (hx : 0 ≤ x) (h : x ≤ y) : L.cap x ≤ L.cap y :=
  min_le_min le_rfl (rpow_le_rpow (div_nonneg hx L.a_pos.le)
    (div_le_div_of_nonneg_right h L.a_pos.le) L.gamma_pos.le)

theorem cap_eq (hx : L.a ≤ x) : L.cap x = 1 :=
  min_eq_left (Real.one_le_rpow (one_le_div L.a_pos |>.mpr hx) L.gamma_pos.le)

theorem cap_read (hx : 0 ≤ x) (ha : x ≤ L.a) : L.a*(L.cap x)^L.δ = x := by
  rw [cap,min_eq_right (Real.rpow_le_one (div_nonneg hx L.a_pos.le)
    ((div_le_one L.a_pos).mpr ha) L.gamma_pos.le),← Real.rpow_mul (div_nonneg hx L.a_pos.le),
    gamma_delta,Real.rpow_one,mul_div_cancel₀ _ L.a_pos.ne']

theorem cap_diff (hx : 0 ≤ x) (h : x ≤ y) :
    L.a*(L.cap y-L.cap x) ≤ L.γ*(y-x) := by
  have hu := L.power_grow (L.cap_spec hx).1 (L.cap_mono hx h) (L.cap_spec (hx.trans h)).2
  have hw : L.a*((L.cap y)^L.δ-(L.cap x)^L.δ) ≤ y-x := by
    rw [mul_sub]
    rcases le_total L.a x with he|he
    · rw [L.cap_eq he,L.cap_eq (he.trans h),sub_self]
      exact sub_nonneg.mpr h
    rw [L.cap_read hx he]
    rcases le_total L.a y with hf|hf
    · rw [L.cap_eq hf,one_rpow,mul_one]
      linarith
    rw [L.cap_read (hx.trans h) hf]
  have ht := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hu L.a_pos.le).trans hw)
    L.gamma_pos.le
  rwa [mul_left_comm L.γ L.a,← mul_assoc L.γ,gamma_delta,one_mul] at ht

end BoundaryDomains.Clock.Curve
