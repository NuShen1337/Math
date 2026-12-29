import Theoretical.Inverse.Advance.OrbitBasics
import Theoretical.Inverse.Advance.CapEstimate
import Theoretical.Inverse.Profiles.FastStep

/-! # The discrepancy between the two comparison maps along an entire interval -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem advance_pos (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ L.advance s := by
  have h₁ := (L.factor_bounds hs).1
  have h₂ := hs.1
  have h₃ := L.b_pos
  have h₄ := L.gamma_pos
  unfold advance
  positivity

theorem advance_mono : MonotoneOn L.advance (Set.Icc 0 1) := by
  intro x hx y hy h
  have hb := L.b_pos
  have hg := L.gamma_pos
  unfold advance
  exact add_le_add (mul_le_mul_of_nonneg_left (L.factor_mono hx.1 h) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul h
      (pow_le_pow_left₀ (L.ratio_pos hx).le (L.ratio_mono hx hy h) _)
        (sq_nonneg _) hy.1) (by positivity))

theorem one_discrepancy (hy : y ∈ Set.Icc (0:ℝ) 1) :
    L.slow y - L.fast y ≤ L.c * L.site y * L.advance (L.site y) := by
  rcases hy.1.eq_or_lt with he|he
  · rw [← he,fast_zero,slow_zero,site_zero,mul_zero,zero_mul,sub_zero]
  have hs : y ∈ Set.Ioc (0:ℝ) 1 := ⟨he,hy.2⟩
  unfold slow fast advance
  linarith only [mul_le_mul_of_nonneg_left (L.cap_estimate hs).2 L.c_pos.le,
    mul_le_mul_of_nonneg_left (L.excess_upper hs) L.c_pos.le]

theorem uniform_discrepancy (j : ℕ) (hy : 0 ≤ y) (hu : y ≤ L.levelAt j) :
    L.slow y-L.fast y ≤ L.stepAt j * L.advance (L.orderAt j) := by
  have hk : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy,hu.trans (L.level_mem j).2⟩
  have he := L.site_mono hk (L.level_closed j) hu
  have hs := (L.site_spec hk).1
  exact (L.one_discrepancy hk).trans (mul_le_mul (mul_le_mul_of_nonneg_left he L.c_pos.le)
    (L.advance_mono hs (L.order_closed j) he) (L.advance_pos hs) (L.step_pos j).le)

end BoundaryDomains.Clock.Curve
