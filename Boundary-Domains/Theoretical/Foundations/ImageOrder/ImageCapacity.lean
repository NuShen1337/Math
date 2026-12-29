import Theoretical.Foundations.FiniteImages.ClockImage

/-! # Cardinality of the block matrices over the extension field -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms Matrix

variable {G : Type} [Group G] [Finite G]

theorem matrix_size (A I : Type) [Finite I] :
    Nat.card (Matrix I I A) = Nat.card A ^ (Nat.card I)^2 := by
  rw [← Nat.card_congr (Matrix.of (m := I) (n := I) (α := A)),Nat.card_fun,
    Nat.card_fun,← pow_mul,sq]

theorem image_capacity (K : Type) [Field K] [Fintype K] [DecidableEq K] (L : Subgroup (SixRows (Carrier K))ˣ) :
    Nat.card L ≤ Nat.card K ^ (36 * (Nat.card K - 1)^2) := by
  have h : Nat.card L ≤ Nat.card (SixRows (Carrier K)) :=
    Nat.card_le_card_of_injective (fun f : L => f.val.val)
      (Units.val_injective.comp Subtype.val_injective)
  refine h.trans_eq ?_
  unfold SixRows PairBlock Carrier
  rw [matrix_size,matrix_size,matrix_size,Nat.card_fin,Nat.card_fin,Nat.card_units,
    ← pow_mul,← pow_mul]
  congr 1
  ring

end BoundaryDomains.RootTable
