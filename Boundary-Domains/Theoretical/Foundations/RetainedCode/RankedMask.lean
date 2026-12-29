import Statement.Foundations.RetainedCode.KeptIndex

/-! # Prefix counts are injective on the surviving indices -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.before_card (H : Games) (e i : ℕ) :
    H.before e i = ((Finset.range i).filter (H.kept e)).card := by
  rw [Games.before,← sum_filter]
  simp

theorem Games.before_lt (hi : H.kept e i) (hij : i < j) :
    H.before e i < H.before e j := by
  rw [Games.before_card,Games.before_card]
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono hij.le),?_⟩
  intro h
  have hh := h (mem_filter.mpr ⟨mem_range.mpr hij,hi⟩)
  exact (lt_irrefl i) (mem_range.mp (mem_filter.mp hh).1)

theorem Games.before_injective (hi : H.kept e i) (hj : H.kept e j)
    (he : H.before e i = H.before e j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((before_lt hi h).ne he).elim
  · exact h
  · exact ((before_lt hj h).ne he.symm).elim

theorem Games.restore_before (hi : H.kept e i) (hl : i < H.width e) :
    H.restore e (H.before e i) = i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    split
    · rename_i he
      exact (before_injective he.1 hi he.2).le
    · exact Nat.zero_le _
  · simpa only [hi,and_self,↓reduceIte,Games.restore] using
      (Finset.le_sup (s := Finset.range (H.width e))
        (f := fun j => if H.kept e j ∧ H.before e j = H.before e i then j else 0)
        (mem_range.mpr hl))

end BoundaryDomains.Effective
