import Theoretical.Inverse.TraceGate.RoundOne
import Theoretical.Inverse.TraceGate.SlotCount
import Theoretical.Inverse.BlockRanks.EntryRank

/-! # Trace comparison with two matrix residuals -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem witness_cost (P Q X : SlotBox k d) :
    (flat P).rank ≤ (flat Q).rank +
      (entryCost (Xᴴ*X-P) + entryCost (Q*X-X)) := by
  have ha : (flat P).rank ≤ entryCost (Xᴴ*X-P) + (flat X).rank := by
    have ht := rows_diff (flat P) (flat (Xᴴ*X))
    rw [flat_mul,flat_star,rank_conjTranspose_mul_self] at ht
    have he := entry_rank (Xᴴ*X-P)
    rw [flat_sub,flat_mul,flat_star] at he
    exact ht.trans (Nat.add_le_add ((rank_reverse _ _).trans he) le_rfl)
  have hb : (flat X).rank ≤ entryCost (Q*X-X) + (flat Q).rank := by
    have ht := rows_diff (flat X) (flat (Q*X))
    have he := entry_rank (Q*X-X)
    rw [flat_sub] at he
    apply ht.trans
    apply Nat.add_le_add ((rank_reverse _ _).trans he)
    rw [flat_mul]
    exact rank_mul_le_left _ _
  omega

theorem slot_lower (hl : l ≤ k) (P : Square d) (X : SlotBox k d) :
    l*d ≤ k*P.rank + lowerError l P X := by
  have h := witness_cost (zone (Square d) k l) (repeatSlot k P) X
  rwa [zone_rank hl,rank_repeated] at h

theorem slot_upper (hu : u ≤ k) (P : Square d) (Y : SlotBox k d) :
    k*P.rank ≤ u*d + upperError u P Y := by
  have h := witness_cost (repeatSlot k P) (zone (Square d) k u) Y
  rwa [zone_rank hu,rank_repeated] at h

end BoundaryDomains.RankRing
