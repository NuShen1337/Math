import Theoretical.Machines.Core.StackMicrostepModel
import Theoretical.Tiling.TilingTapeWindowModel

namespace NPOracle.StackMicrostep

open GridTiling.TapeWindow

variable {K : Type} {Γ : K → Type} {n : Nat}

/-- Tape cells store one symbol from each stack, with empty cells
represented by `none`. Stack heads share the first column. -/
abbrev Column (Γ : K → Type) := Heads Γ

def stackColumns (tapes : Stacks Γ) (i : Fin (n + 1)) : Column Γ :=
  fun k => (tapes k)[i.val]?

def fitsColumns (tapes : Stacks Γ) (n : Nat) : Prop :=
  ∀ k, (tapes k).length ≤ n + 1

variable [DecidableEq K]

def StackAction.localWrite (action : StackAction Γ) (window : Window (Column Γ)) : Column Γ :=
  match action with
  | .keep => window.center
  | .push k symbol =>
    Function.update window.center k ((window.left.map fun c => c k).getD (some symbol))
  | .pop k =>
    Function.update window.center k ((window.right.map fun c => c k).getD none)

/-- A push can use the eastmost stack cell only when that cell is empty.
The same guard handles capacity one. -/
def StackAction.fitsEast (action : StackAction Γ) (east : Column Γ) : Prop :=
  match action with
  | .push k _ => east k = none
  | _ => True

end NPOracle.StackMicrostep
