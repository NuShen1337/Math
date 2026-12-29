import Theoretical.Inverse.Profiles.CostGrowth
import Theoretical.Inverse.Profiles.GainSlope

/-! # The faster comparison is also increasing and nonexpansive -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem fast_diff (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ L.fast y-L.fast x ∧ L.fast y-L.fast x ≤ y-x := by
  have hm := L.cap_mono hx h
  obtain ⟨hl,hu⟩ := L.excess_diff (L.cap_spec hx) (L.cap_spec (hx.trans h)) hm
  have hb : (L.b*L.γ)^2 ≤ (1/32:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg L.b_pos.le L.gamma_pos.le) L.b_gamma 2
  have hg := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm)
  have ht : L.excess (L.cap y)-L.excess (L.cap x) ≤ L.cap y-L.cap x := by linarith
  have hh : L.c*2*L.γ ≤ L.a := by rw [c]; linarith [L.b_gamma,L.a_large]
  have hw := mul_le_mul_of_nonneg_left (L.cap_diff hx h)
    (mul_nonneg L.c_pos.le (by norm_num : (0:ℝ) ≤ 2))
  have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h)
  have he : L.c*2*(L.cap y-L.cap x) ≤ y-x := by
    apply le_of_mul_le_mul_left _ L.a_pos
    linarith only [hw,h₁]
  unfold fast
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left ht L.c_pos.le]
  · linarith only [mul_nonneg L.c_pos.le hl,mul_le_mul_of_nonneg_left hm L.c_pos.le]

theorem fast_mono : MonotoneOn L.fast (Set.Icc 0 1) :=
  fun _ hx _ _ h => sub_nonneg.mp (L.fast_diff hx.1 h).1

theorem fast_zero : L.fast 0 = 0 := by
  simp [fast,cap,zero_rpow L.gamma_pos.ne',excess]

theorem fast_interval (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L.fast x ∈ Set.Icc (0:ℝ) 1 := by
  have hh := L.fast_diff le_rfl hx.1
  rw [L.fast_zero,sub_zero,sub_zero] at hh
  exact ⟨hh.1,hh.2.trans hx.2⟩

end BoundaryDomains.Clock.Curve
