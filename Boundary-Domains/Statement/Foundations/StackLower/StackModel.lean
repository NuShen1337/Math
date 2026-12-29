import Statement.Foundations.StackLower.StackStatements

/-! # Finite binary stacks with distinct input and output tapes -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

def Layout.machine (L : Layout) (main : List Command) : FinTM2 where
  K := L.Id
  k₀ := L.reg 0
  k₁ := L.reg 1
  Γ _ := Bool
  Λ := L.Label
  main := L.label main
  σ := Option Bool
  initialState := none
  m := L.code

def Command.machine (p : Command) : FinTM2 := p.layout.machine [p]

end BoundaryDomains.Bounded.Stack
