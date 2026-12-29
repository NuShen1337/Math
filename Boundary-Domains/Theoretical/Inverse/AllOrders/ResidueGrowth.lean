import Theoretical.Inverse.AllOrders.InvariantSum
import Theoretical.Inverse.AllOrders.ResidueReach

/-! # An incomplete residue set grows at each step -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

theorem reached_growth (a : ℕ) [NeZero a] (h0 : 0 ∈ D)
    (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D)
    (hg : ∀ l : ℕ, l.Prime → ∃ e ∈ D, 0 < e ∧ e ≤ B ∧ ¬ l ∣ e) (k : ℕ) :
    reached D a B k = univ ∨ k+1 ≤ (reached D a B k).card := by
  induction k with
  | zero => exact Or.inr (card_pos.mpr ⟨0,reached_zero h0⟩)
  | succ k ih =>
    have hs : reached D a B k ⊆ reached D a B (k+1) := reached_mono (Nat.le_succ _)
    by_cases h : reached D a B (k+1) ⊆ reached D a B k
    · left
      rw [Subset.antisymm h hs]
      apply full_by_translation _ ⟨0,reached_zero h0⟩
      intro l hl
      obtain ⟨e,he,_,hb,hn⟩ := hg l hl
      exact ⟨e,hn,fun _ hr => h (reached_next ha he hb hr)⟩
    · rcases ih with he|he
      · rw [he] at hs
        exact Or.inl (Subset.antisymm (subset_univ _) hs)
      · exact Or.inr (Nat.succ_le_of_lt (he.trans_lt (card_lt_card ⟨hs,h⟩)))

theorem reached_all (a : ℕ) [NeZero a] (h0 : 0 ∈ D)
    (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D)
    (hg : ∀ l : ℕ, l.Prime → ∃ e ∈ D, 0 < e ∧ e ≤ B ∧ ¬ l ∣ e) :
    reached D a B a = univ := by
  refine (reached_growth a h0 ha hg a).resolve_right ?_
  intro h
  have he := h.trans (card_le_univ _)
  rw [ZMod.card] at he
  exact Nat.not_succ_le_self _ he

end BoundaryDomains.Phase
