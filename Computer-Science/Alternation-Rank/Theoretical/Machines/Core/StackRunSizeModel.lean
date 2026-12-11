import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.StackRunSize

open Turing StateTransition

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

/-- The largest number of pushes along any branch of one instruction. -/
def pushBound : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBound q
  | .branch _ y n => max (pushBound y) (pushBound n)
  | .goto _ | .halt => 0

/-- The maximal number of pushes in a step is a machine constant. -/
def machineBound (M : FinTM2) : Nat :=
  letI := M.ΛFin
  Finset.univ.sup (fun l => pushBound (M.m l))

end NPOracle.StackRunSize
