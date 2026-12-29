import Theoretical.Foundations.StackLower.StorageLabels

/-! # Restricting an unbounded store to the finite bank of the program -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Layout.cells_put (hi : i < L.last+2) (s : Store) (q : Bits) :
    L.cells (put s i q) = Function.update (L.cells s) (L.reg i) q := by
  funext j
  by_cases hj : j = L.reg i
  · subst j
    rw [Function.update_self,Layout.cells,Layout.reg_val hi,put,ite_eq_left rfl]
  · have hn : j.val ≠ i := fun e => hj (Fin.ext (e.trans (Layout.reg_val hi).symm))
    rw [Function.update_of_ne hj,Layout.cells,put,ite_eq_right hn]
    rfl

theorem Layout.distinct_io (L : Layout) : L.reg 0 ≠ L.reg 1 := by
  intro he
  have h := congrArg Fin.val he
  rw [Layout.reg_val (by omega : 0 < L.last+2),Layout.reg_val (by omega : 1 < L.last+2)] at h
  contradiction

end BoundaryDomains.Bounded.Stack
