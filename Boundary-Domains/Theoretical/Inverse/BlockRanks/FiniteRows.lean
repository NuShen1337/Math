import Statement.Inverse.BlockRanks.BlockData

/-! # Rank inequalities on arbitrary finite row and column sets -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Fintype J]

theorem rows_add (A B : Matrix I J ℂ) : (A+B).rank ≤ A.rank+B.rank := by
  rw [Matrix.rank,mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rows_sum (S : Finset K) (A : K → Matrix I J ℂ) :
    (∑ i ∈ S, A i).rank ≤ ∑ i ∈ S, (A i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (rows_add _ _).trans (Nat.add_le_add_left ih _)

theorem rows_diff (A B : Matrix I J ℂ) : A.rank ≤ (A-B).rank+B.rank := by
  simpa only [sub_add_cancel] using rows_add (A-B) B

end BoundaryDomains.RankRing
