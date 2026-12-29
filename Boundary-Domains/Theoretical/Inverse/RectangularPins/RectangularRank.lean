import Statement.Inverse.RectangularPins.PinData
import Theoretical.Inverse.BlockRanks.EntryRank
import Theoretical.Inverse.BlockRanks.FlatRepeat

/-! # Entry costs bound the ranks of the two rectangular comparisons -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Fintype J]

theorem rank_change_cost [Fintype I] (A B : Grid I J d) :
    (flat A).rank ≤ (flat B).rank + entryCost (A-B) := by
  rw [Nat.add_comm]
  apply (rows_diff (flat A) (flat B)).trans
  rw [← flat_sub]
  exact Nat.add_le_add_right (entry_rank _) _

theorem low_comparison_rank (p : Pin I J (Square d) k l u) :
    l*d ≤ k*(flat p.cut).rank + p.lowCost := by
  have ha := rank_change_cost (1 : Grid (Fin l) (Fin l) d) (p.lowᴴ*p.low)
  rw [flat_one,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    flat_mul,flat_star,rank_conjTranspose_mul_self] at ha
  have hb := rank_change_cost p.low (copies k p.cut * p.low)
  rw [flat_mul] at hb
  have hc := rank_mul_le_left (flat (copies k p.cut)) (flat p.low)
  rw [flat_copies_rank,Nat.mul_comm _ k] at hc
  unfold Pin.lowCost
  omega

theorem high_comparison_rank (p : Pin I J (Square d) k l u) :
    k*(flat p.support).rank ≤ u*d + p.highCost := by
  have ha := rank_change_cost (copies k p.support) (p.highᴴ*p.high)
  rw [flat_copies_rank,Nat.mul_comm _ k,flat_mul,flat_star,rank_conjTranspose_mul_self] at ha
  have hb := rank_le_card_height (flat p.high)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
  exact ha.trans (Nat.add_le_add_right hb _)

end BoundaryDomains.RankRing
