import Theoretical.Witness.ProbabilityModel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

open scoped Polynomial

namespace NPOracle

namespace SumCheck

variable {F : Type} [Field F]

def partialSum (f : List F → F) (prefixValues : List F) : Nat → F
  | 0 => f prefixValues
  | r + 1 => partialSum f (prefixValues ++ [0]) r + partialSum f (prefixValues ++ [1]) r

def passes [DecidableEq F] (f : List F → F) (prover : List F → F[X])
    (degreeBound : Nat) (prefixValues : List F) : {r : Nat} → (Fin r → F) → F → Bool
  | 0, _, claim => decide (claim = f prefixValues)
  | r + 1, tape, claim =>
    let g := prover prefixValues
    let z := tape 0
    decide (g.natDegree ≤ degreeBound) &&
      decide (g.eval 0 + g.eval 1 = claim) &&
      passes f prover degreeBound (prefixValues ++ [z]) (fun i : Fin r => tape i.succ) (g.eval z)

end SumCheck

end NPOracle
