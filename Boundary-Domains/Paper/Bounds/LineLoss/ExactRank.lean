import Paper.Bounds.LineLoss.PairOverlap

/-! # A positive overlap has rank one up to the orthogonal endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {x t : ℝ}

theorem line_rank (hx : 0 < x) (hu : x ≤ 1) :
    (linePair x false * linePair x true).rank = 1 := by
  have hi := moving_unit ⟨hx.le,hu⟩
  have he : firstAxisᴴ * (linePair x false * linePair x true) * movingAxis x =
      (x:ℂ) • (1 : Square 1) := by
    rw [linePair,linePair,← Matrix.mul_assoc firstAxisᴴ,
      ← Matrix.mul_assoc firstAxisᴴ,first_unit,Matrix.one_mul,Matrix.mul_assoc firstAxisᴴ,
      Matrix.mul_assoc (movingAxis x),
      hi,Matrix.mul_one,axis_cross]
  have ht : ((x:ℂ) • (1 : Square 1)).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero,Fintype.card_fin]
    simp [hx.ne']
  have hr : 1 ≤ (linePair x false * linePair x true).rank := by
    rw [← ht,← he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact le_antisymm ((rank_mul_le_left _ _).trans_eq (line_units ⟨hx.le,hu⟩ false).2) hr

end BoundaryDomains.Bounds.Loss
