import Theoretical.Inverse.Profiles.RatioBound

/-! # An endpoint-safe Lipschitz estimate for the correction term -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem gain_diff (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ y) :
    0 ≤ y*L.ratio y-x*L.ratio x ∧ y*L.ratio y-x*L.ratio x ≤ 2*L.γ*(y-x) := by
  refine ⟨sub_nonneg.mpr (mul_le_mul h (L.ratio_mono hx hy h)
    (L.ratio_pos hx).le hy.1),?_⟩
  have ht := mul_le_mul_of_nonneg_right (add_le_add (L.ratio_bounds hx).2
    (L.ratio_bounds hy).2) (sub_nonneg.mpr h)
  linarith [L.ratio_weighted hx hy h]

theorem excess_diff (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ y) :
    0 ≤ L.excess y-L.excess x ∧ L.excess y-L.excess x ≤
      (28/5:ℝ)*(L.b*L.γ)^2*(y-x) := by
  obtain ⟨hl,hu⟩ := L.gain_diff hx hy h
  have hg := L.gamma_pos
  have hs : y*L.ratio y + x*L.ratio x ≤ 2*L.γ := by
    rw [two_mul]
    exact add_le_add ((mul_le_of_le_one_left (L.ratio_pos hy).le hy.2).trans
      (L.ratio_bounds hy).2) ((mul_le_of_le_one_left (L.ratio_pos hx).le hx.2).trans
      (L.ratio_bounds hx).2)
  have hn := add_nonneg (mul_nonneg hy.1 (L.ratio_pos hy).le)
    (mul_nonneg hx.1 (L.ratio_pos hx).le)
  have he := mul_le_mul hu hs hn (by have := sub_nonneg.mpr h; positivity)
  have hc : 0 ≤ (7/5:ℝ)*L.b^2 := by positivity
  unfold excess
  constructor
  · linarith only [mul_nonneg hc (mul_nonneg hl hn)]
  · linarith only [mul_le_mul_of_nonneg_left he hc]

theorem excess_mono : MonotoneOn L.excess (Set.Icc 0 1) :=
  fun _ hx _ hy h => sub_nonneg.mp (L.excess_diff hx hy h).1

end BoundaryDomains.Clock.Curve
