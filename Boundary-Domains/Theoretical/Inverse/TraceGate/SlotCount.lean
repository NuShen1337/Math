import Theoretical.Inverse.TraceGate.SlotColumns

/-! # Rank of an initial collection of slots -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem slot_count (hl : l ≤ k) :
    Fintype.card {i : Fin k // i.val < l} = l := by
  let e : {i : Fin k // i.val < l} ≃ Fin l :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt hl⟩,i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem zone_rank (hl : l ≤ k) (d : ℕ) : (flat (zone (Square d) k l)).rank = l*d := by
  rw [flat_zone,rank_diagonal]
  simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
  let e : {i : Fin k × Fin d // i.1.val < l} ≃ {i : Fin k // i.val < l} × Fin d :=
    ⟨fun i => (⟨i.val.1,i.property⟩,i.val.2),fun i => ⟨(i.1.val,i.2),i.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,slot_count hl]

end BoundaryDomains.RankRing
