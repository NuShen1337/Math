import Theoretical.Machines.SAT.RawSATBatchMachineModel
import Theoretical.Witness.ProbabilityModel

namespace NPOracle.RawSATBatch

open Turing Polynomial BitOracleTime

/-- A single finite oracle machine, a polynomial number of fair bits,
and a polynomial clock in the original input length. Its transcript of
actual oracle calls is independent of all oracle replies. -/
structure PolynomialSATBatchDecision where
  machine : Machine
  coins : Polynomial Nat
  time : Polynomial Nat
  batch : (word : List Bool) → (Fin (coins.eval word.length) → Bool) → List (List Bool)
  output : (List Bool → Bool) → (word : List Bool) → (Fin (coins.eval word.length) → Bool) → Bool
  runs : ∀ oracle word tape,
    ∃ c, TraceWithin (machine.step oracle) machine.queryAt
      (initList machine.base ((beforeInput word tape).map machine.inputAlphabet.symm)) c (time.eval word.length)
      (batch word tape) ∧ c.l = none ∧
      (c.stk machine.base.k₁).map machine.outputAlphabet = [output oracle word tape]

def BPPWithSATBatch (language : List Bool → Prop) : Prop :=
  ∃ alg : PolynomialSATBatchDecision, ∀ word,
    3 * eventCount (Fin (alg.coins.eval word.length) → Bool)
      (fun tape => alg.output answerBit word tape ≠ characteristic language word) ≤
      Fintype.card (Fin (alg.coins.eval word.length) → Bool)

end NPOracle.RawSATBatch
