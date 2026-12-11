import Theoretical.Machines.Core.StackMicrostepRowModel

namespace NPOracle.StackMicrostep

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice]
variable {program : Program Γ Λ σ Choice} {time n : Nat}

abbrev Tableau (program : Program Γ Λ σ Choice) (time n : Nat) :=
  Fin (time + 1) → Row program n

structure TableauValid (table : Tableau program time n) : Prop where
  rows : ∀ t, RowValid (table t)
  shift : ∀ t u : Fin (time + 1), t.val + 1 = u.val →
    ∀ i, vertical (table t i) (table u i).center

structure FittedTrace (program : Program Γ Λ σ Choice) (n : Nat)
    (states : Fin (time + 1) → State Γ Λ σ) : Prop where
  fits : ∀ t, fitsColumns (states t).tapes n
  transitions : ∀ t u : Fin (time + 1), t.val + 1 = u.val →
    ∃ choice, transition program choice (states t) = some (states u)

end NPOracle.StackMicrostep
