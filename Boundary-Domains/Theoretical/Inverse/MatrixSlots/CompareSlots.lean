import Theoretical.Inverse.MatrixSlots.SlotBasis

/-! # Filling the trace slots by an exact matrix witness -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem slot_witness {P : Square d} (hp : IsProjection P)
    (hl : l ≤ k) (he : l*d ≤ k*P.rank) :
    ∃ X : SlotBox k d, Xᴴ*X=zone (Square d) k l ∧ repeatSlot k P * X=X := by
  have h : (packGrid k d (zone (Square d) k l)).rank ≤
      (packGrid k d (repeatSlot k P)).rank := by
    rw [pack_rank,pack_rank,zone_rank hl,rank_repeated]
    exact he
  obtain ⟨A,ha,hb⟩ := transport_into (pack_zone k l d) (pack_repeat k hp) h
  obtain ⟨X,rfl⟩ := (packGrid k d).surjective A
  exact ⟨X,(packGrid k d).injective (by rw [pack_mul,pack_star,ha]),
    (packGrid k d).injective (by rw [pack_mul,hb])⟩

end BoundaryDomains.RankRing
