import Theoretical.Inverse.Potential.PotentialOrder
import Theoretical.Inverse.Advance.ArcDelta

/-! # A discrete bound across the cutoff without switching limits and integrals -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem potential_increase (h : x ≤ y) {z : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ L.γ) (hk : z*(1-x) ≤ 1) :
    (y-x)*z^2 ≤ L.potential y-L.potential x := by
  have hs := pow_le_pow_left₀ hz hu 2
  rcases le_total (1-L.δ) x with hl|hl
  · rw [L.potential_line hl,L.potential_line (hl.trans h)]
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)]
  have hv : 1-L.δ < 1 := sub_lt_self _ L.delta_pos
  rcases le_total y (1-L.δ) with hh|hh
  · simp only [potential,ite_eq_left hl,ite_eq_left hh]
    exact inverse_square_step h (hh.trans_lt hv) hz hk
  rw [L.potential_line hh,potential,ite_eq_left hl]
  have he := inverse_square_step hl hv hz hk
  rw [L.tip] at he
  linarith only [he,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh)]

theorem potential_drop (j : ℕ) :
    (16/17:ℝ)*L.c*L.orderAt j*((93/100:ℝ)*L.ratio (L.orderAt j))^2 ≤
      L.potential ((L.orderAt j)^L.δ) - L.potential ((L.orderAt (j+1))^L.δ) := by
  have hx := L.order_closed (j+1)
  have hv : L.ratio (L.orderAt (j+1)) * (1-(L.orderAt (j+1))^L.δ) ≤ 1 := by
    rw [L.ratio_eq hx]; exact sub_le_self _ hx.1
  have hh := L.potential_increase (L.fraction_mono j) (L.ratio_pos hx).le (L.ratio_bounds hx).2 hv
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 93/100) (L.ratio_pos (L.order_closed j)).le
  exact (mul_le_mul (L.drop_bounds j).1 (pow_le_pow_left₀ hn (L.ratio_step j) 2)
    (sq_nonneg _) (sub_nonneg.mpr (L.fraction_mono j))).trans hh

end BoundaryDomains.Clock.Curve
