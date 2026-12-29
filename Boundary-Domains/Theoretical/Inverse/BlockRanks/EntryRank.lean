import Theoretical.Inverse.BlockRanks.EntryMatrix

/-! # Block rank is bounded by the sum of all entry ranks -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem entry_rank [Fintype I] [Fintype J] (A : Grid I J d) :
    (flat A).rank ≤ entryCost A := by
  rw [rebuild,entryCost]
  refine (rows_sum _ _).trans (sum_le_sum fun i _ => (rows_sum _ _).trans ?_)
  exact sum_le_sum fun j _ => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end BoundaryDomains.RankRing
