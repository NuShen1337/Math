import Statement.Foundations.LoopMachine.OpenRegister
import Theoretical.Foundations.LoopMachine.StoreUpdate

/-! # Inserting a stack commutes with every write to a renamed slot -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

theorem insert_read (r : ℕ) (u : Bits) (s : Store) (i : ℕ) :
    insertAt r u s (nextSlot r i) = s i := by
  simp only [insertAt,nextSlot]
  split_ifs <;> first | rfl | omega

theorem insert_put (r : ℕ) (u : Bits) (s : Store) (i : ℕ) (w : Bits) :
    insertAt r u (put s i w) = put (insertAt r u s) (nextSlot r i) w := by
  funext j
  by_cases e : j = nextSlot r i
  · rw [e,insert_read,put_here,put_here]
  simp only [put,ite_eq_right e,insertAt]
  unfold nextSlot at e
  split at e <;> split_ifs <;> first | rfl | omega

theorem insert_clear {r : ℕ} {s : Store} (h : ∀ j, r ≤ j → s j = []) (u : Bits) :
    insertAt r u s = put s r u := by
  funext j
  rcases lt_trichotomy j r with hl | he | hg
  · simp [insertAt,put,hl,hl.ne]
  · simp [insertAt,put,he]
  · simp [insertAt,put,hg.not_gt,hg.ne',h (j-1) (by omega),h j hg.le]

end BoundaryDomains.Bounded.Stack
