import Theoretical.Inverse.Profiles.FastStep

/-! # A uniform lower bound for increments of the fast comparison -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y : ℝ} {d : ℕ} {R H : Square d}

theorem fast_increment (hx : 0 ≤ x) (h : x ≤ y) :
    (3/4:ℝ) * (y-x) ≤ L.fast y-L.fast x := by
  have hm := L.cap_mono hx h
  have hu := (L.excess_diff (L.cap_spec hx) (L.cap_spec (hx.trans h)) hm).2
  have hb : (L.b*L.γ)^2 ≤ (1/32:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg L.b_pos.le L.gamma_pos.le) L.b_gamma 2
  have hg := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm)
  have ht : L.excess (L.cap y)-L.excess (L.cap x) ≤ L.cap y-L.cap x := by linarith
  have hh : L.c*8*L.γ ≤ L.a := by rw [c]; linarith [L.b_gamma,L.a_large]
  have hw := mul_le_mul_of_nonneg_left (L.cap_diff hx h)
    (mul_nonneg L.c_pos.le (by norm_num : (0:ℝ) ≤ 8))
  have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)
  have he : L.c*8*(L.cap y-L.cap x) ≤ y-x := by
    apply le_of_mul_le_mul_left _ L.a_pos
    linarith only [hw,h₁]
  unfold fast
  linarith only [he,mul_le_mul_of_nonneg_left ht L.c_pos.le]

theorem fast_increasing : StrictMonoOn L.fast (Set.Icc 0 1) := by
  intro x hx y _ h
  exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 3/4) (sub_pos.mpr h)).trans_le
    (L.fast_increment hx.1 h.le))

end BoundaryDomains.Clock.Curve
