import Theoretical.Foundations.StackLower.StorageUpdates

/-! # The standard initial and final TM2 configurations -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

theorem Command.input_eq (p : Command) (x : Bits) :
    initList p.machine x = p.layout.atSite [p] (put blank 0 x) := by
  unfold initList Command.machine Layout.machine Layout.atSite
  dsimp only
  rw [Layout.cells_put (by omega : 0 < p.layout.last+2)]
  congr 1
  funext j
  by_cases h : j = p.layout.reg 0
  · subst j
    rw [Function.update_self]
    simp
  · rw [Function.update_of_ne h]
    rw [dite_eq_right h]
    rfl

theorem Command.output_eq (p : Command) (y : Bits) :
    haltList p.machine y = p.layout.stopped (put blank 1 y) := by
  unfold haltList Command.machine Layout.machine Layout.stopped
  dsimp only
  rw [Layout.cells_put (by omega : 1 < p.layout.last+2)]
  congr 1
  funext j
  by_cases h : j = p.layout.reg 1
  · subst j
    rw [Function.update_self]
    simp
  · rw [Function.update_of_ne h]
    rw [dite_eq_right h]
    rfl

end BoundaryDomains.Bounded.Stack
