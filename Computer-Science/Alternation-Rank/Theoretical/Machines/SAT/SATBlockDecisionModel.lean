import Theoretical.Machines.SAT.SATBlockMatrixTMModel

namespace NPOracle.SATBlockMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

/-- Observe a halting bit at the output port within the certified clock. -/
def returns (G R : Generator) (coins calls : Polynomial Nat) (word first second third : List Bool)
    (bit : Bool) : Prop :=
  ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step
    (start G R (uniformLayout G coins calls word.length) word first second third)
    (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [bit]

end NPOracle.SATBlockMatrixTM
