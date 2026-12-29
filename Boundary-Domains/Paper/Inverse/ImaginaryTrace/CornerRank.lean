import Theoretical.Inverse.ImaginaryTrace.ReadWitnesses
import Theoretical.Inverse.ImaginaryTrace.RelativeCost
import Paper.Inverse.TraceNormalization.EqualOnProjections

/-! # The normalized quotient rank increases by at most two under the common compression -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem coordinate_corner_rank (F : FrameChoice D) (bar : Bool) (A : D.Rows)
    (i : D.index) : (F.oriented bar A i).rank ≤ (A i).rank := by
  have hr : (F.read A i).rank ≤ (A i).rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  cases bar
  · exact hr
  · change ((F.read A i)ᴴ)ᵀ.rank ≤ (A i).rank
    rw [rank_transpose,rank_conjTranspose]
    exact hr

theorem quotient_corner_rank (F : FrameChoice D) (bar : Bool) (A : D.Rows) :
    F.target.rk (Matrix.of fun _ _ : Unit => F.target.reduce (F.oriented bar A)) ≤
      2 * D.rk (Matrix.of fun _ _ : Unit => D.reduce A) := by
  apply le_of_tendsto_of_tendsto (scalar_rank_limit (F.oriented bar A))
    ((scalar_rank_limit A).const_mul 2)
  exact Eventually.of_forall fun i =>
    relative_corner (D.pos i) (F.twice i) (coordinate_corner_rank F bar A i)

theorem read_zero (F : FrameChoice D) (bar : Bool) :
    F.target.reduce (F.oriented bar 0) = 0 := by
  have h : F.oriented bar 0 = 0 := by
    funext i
    cases bar <;> simp [FrameChoice.oriented,conjugateRows,FrameChoice.read]
  rw [h,map_zero]

end BoundaryDomains.Moment
