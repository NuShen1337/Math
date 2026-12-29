import Theoretical.Inverse.RectangularPins.RectangularRank

/-! # Transfer from the cut and support to the original rectangular rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem rectangular_cost [Fintype I] [Fintype J] (p : Pin I J (Square d) k l u)
    (Z : Grid I J d) :
    l*d ≤ k*(flat Z).rank + k*p.lowerLoss Z + p.lowCost ∧
    k*(flat Z).rank ≤ u*d + k*p.upperLoss Z + p.highCost := by
  have hlo : (flat p.cut).rank ≤ (flat Z).rank + p.lowerLoss Z := by
    apply (rank_change_cost _ (p.back*Z)).trans
    rw [flat_mul]
    exact Nat.add_le_add_right (rank_mul_le_right _ _) _
  have hhi : (flat Z).rank ≤ (flat p.support).rank + p.upperLoss Z := by
    apply (rank_change_cost _ (Z*p.support)).trans
    rw [flat_mul]
    exact Nat.add_le_add_right (rank_mul_le_right _ _) _
  have hl := Nat.mul_le_mul_left k hlo
  have hu := Nat.mul_le_mul_left k hhi
  rw [Nat.mul_add] at hl hu
  have hm := low_comparison_rank p
  have hn := high_comparison_rank p
  omega

end BoundaryDomains.RankRing
