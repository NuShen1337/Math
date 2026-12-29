import Theoretical.Inverse.RankScalars.GramCancel

/-! # A rational separator excludes every other real root -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem real_star (hc : PreservesStar c) (x : ℝ) : star (c (x:ℂ)) = c (x:ℂ) := by
  rw [← hc,Complex.star_def,Complex.conj_ofReal]

theorem real_square (hc : PreservesStar c) (h : y ≤ x) :
    let M := c ((Real.sqrt (x-y) : ℝ) : ℂ)
    star M * M = c (x:ℂ) - c (y:ℂ) := by
  dsimp only
  rw [real_star hc,← map_mul,← Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr h),
    Complex.ofReal_sub,map_sub]

theorem separated_kernel (hc : PreservesStar c) (he : PreservesStar e) (hy : y < x)
    (h : c (x:ℂ) * Y = e (y:ℂ) * Y) : Y = 0 := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hy
  apply scalar_kernel (z := ((Real.sqrt (x-q) : ℝ) : ℂ)) c
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr hq')).ne')
  apply gram_kernel (B := e ((Real.sqrt (q-y) : ℝ) : ℂ))
  have h₁ := real_square hc hq'.le
  have h₂ := real_square he hq.le
  dsimp only at h₁ h₂
  rw [h₁,h₂,Complex.ofReal_ratCast,rational_value c e,sub_add_sub_cancel,sub_mul,h,sub_self]

theorem distinct_kernel (hc : PreservesStar c) (he : PreservesStar e) (hxy : x ≠ y)
    (h : c (x:ℂ) * Y = e (y:ℂ) * Y) : Y = 0 := by
  rcases lt_or_gt_of_ne hxy with h'|h'
  · exact separated_kernel he hc h' h.symm
  · exact separated_kernel hc he h' h

end BoundaryDomains.RankRing
