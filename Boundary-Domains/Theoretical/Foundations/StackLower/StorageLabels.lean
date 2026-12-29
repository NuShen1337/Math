import Statement.Foundations.StackLower.StackState

/-! # Every listed continuation executes its own statement -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Layout.label_val (h : w ∈ L.places) : (L.label w).val = w := by
  rw [Layout.label,dite_eq_left h]

theorem Layout.label_empty (L : Layout) : (L.label []).val = [] := by
  unfold Layout.label
  split <;> rfl

theorem Layout.reg_val (hi : i < L.last+2) : (L.reg i).val = i := by
  exact Nat.mod_eq_of_lt hi

theorem Layout.read_cell (hi : i ≤ L.last) (s : Store) : L.cells s (L.reg i) = s i := by
  rw [Layout.cells,Layout.reg_val (by omega : i < L.last+2)]

theorem Layout.step_at (h : w ∈ L.places) (s : Store) :
    TM2.step L.code (L.atSite w s) = some (TM2.stepAux (L.line w) none (L.cells s)) := by
  rw [Layout.atSite,TM2.step,Layout.code,Layout.label_val h]

theorem Layout.last_step (L : Layout) (s : Store) :
    TM2.step L.code (L.atSite [] s) = some (L.stopped s) := by
  rw [Layout.atSite,TM2.step,Layout.code,Layout.label_empty]
  rfl

end BoundaryDomains.Bounded.Stack
