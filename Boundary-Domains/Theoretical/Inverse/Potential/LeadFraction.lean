import Theoretical.Inverse.Advance.OrbitBasics

/-! # Concavity propagates a fractional lead by one clock step -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem chord_input (j : ℕ) (h : 0 ≤ t) (hu : t ≤ 1) :
    L.levelAt j - t*L.stepAt j ∈ Set.Icc (0:ℝ) 1 := by
  have hl := (L.level_closed (j+1)).1
  rw [level_step] at hl
  exact ⟨by linarith [mul_le_of_le_one_left (L.step_pos j).le hu],
    (sub_le_self _ (mul_nonneg h (L.step_pos j).le)).trans (L.level_mem j).2⟩

theorem chord (j : ℕ) (h : 0 ≤ t) (hu : t ≤ 1) :
    L.levelAt (j+1)-t*L.stepAt (j+1) ≤ L.slow (L.levelAt j-t*L.stepAt j) := by
  have hc := L.slow_concave.2 (L.level_closed j) (L.level_closed (j+1))
    (sub_nonneg.mpr hu) h (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hc
  have he : (1-t)*L.levelAt j+t*L.levelAt (j+1) = L.levelAt j-t*L.stepAt j := by
    rw [level_step]
    ring
  rw [he,← L.level_next j,← L.level_next (j+1),L.level_step (j+1)] at hc
  linarith only [hc]

end BoundaryDomains.Clock.Curve
