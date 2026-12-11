import Theoretical.Machines.Core.StackMicrostepModel
import Mathlib.Data.Finset.Lattice.Fold

namespace NPOracle.StackMicrostep

open Turing

variable {K Λ σ Choice : Type} {Γ : K → Type}

def instructionClock [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice) : Nat :=
  (Finset.univ : Finset (Choice × Λ)).sup (fun v => statementClock (program v.1 v.2) + 1)

end NPOracle.StackMicrostep
