import Paper.Bounds.LineLoss.ExactRank

/-! # Score and error functionals on the one-edge table -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {x t : ℝ}

theorem line_edges : edges lineEdge = {(false,true)} := by
  ext ⟨u,v⟩
  rw [edges,mem_filter,mem_singleton]
  simp [lineEdge]

theorem line_score (hx : x ∈ Set.Icc (0:ℝ) 1) : score (linePair x) = 1 := by
  have he (i) := (line_units hx i).2
  unfold score totalRank
  simp only [he]
  norm_num

theorem line_soft (x : ℝ) : traceError lineEdge (linePair x) = x^2/2 := by
  simp [traceError,lineEdge,line_trace]

theorem line_price (hx : 0 < x) (hu : x ≤ 1) :
    price lineEdge (linePair x) = 1/2 := by
  rw [price,line_edges,sum_singleton,line_rank hx hu]
  norm_num

theorem line_free : price lineEdge (linePair 0) = 0 := by
  rw [price,line_edges,sum_singleton,line_zero,Matrix.rank_zero]
  simp

end BoundaryDomains.Bounds.Loss
