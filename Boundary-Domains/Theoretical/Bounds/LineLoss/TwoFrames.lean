import Statement.Bounds.LineLoss.MovingPair
import Theoretical.Bounds.Weights.GramLower

/-! # The two coordinate isometries and their scalar overlap -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical
variable {x t : ℝ}

theorem first_unit : firstAxisᴴ * firstAxis = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [firstAxis,Matrix.mul_apply]

theorem moving_unit (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (movingAxis x)ᴴ * movingAxis x = 1 := by
  obtain ⟨hl,hu⟩ := hx
  have hr : (Real.sqrt (1-x^2):ℂ)^2 = 1-(x:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (by nlinarith : 0 ≤ 1-x^2)
  ext i j
  fin_cases i
  fin_cases j
  simp [movingAxis,Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination hr

theorem axis_cross (x : ℝ) : firstAxisᴴ * movingAxis x = (x:ℂ) • (1 : Square 1) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [firstAxis,movingAxis,Matrix.mul_apply,Fin.sum_univ_two]

theorem line_units (hx : x ∈ Set.Icc (0:ℝ) 1) (i : Bool) :
    IsProjection (linePair x i) ∧ (linePair x i).rank = 1 := by
  cases i
  · exact frame_projection first_unit
  · exact frame_projection (moving_unit hx)

end BoundaryDomains.Bounds.Loss
