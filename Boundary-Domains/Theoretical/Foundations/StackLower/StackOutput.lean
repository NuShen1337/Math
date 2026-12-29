import Theoretical.Foundations.StackLower.StackSimulation
import Theoretical.Foundations.StackLower.StackTape

/-! # A final halt transition after the output is ready -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Runs.output {x y : Bits} (h : Runs p (put blank 0 x) (put blank 1 y) k) :
    (flip bind p.machine.step)^[k+1] (some (initList p.machine x)) =
      some (haltList p.machine y) := by
  rw [Command.input_eq,Command.output_eq]
  exact h.finish

theorem Runs.in_time {x y : Bits} (h : Runs p (put blank 0 x) (put blank 1 y) k)
    (hk : k ≤ l) : Nonempty (TM2OutputsInTime p.machine x (some y) (l+1)) := by
  exact ⟨⟨⟨k+1,h.output⟩,Nat.add_le_add_right hk 1⟩⟩

end BoundaryDomains.Bounded.Stack
