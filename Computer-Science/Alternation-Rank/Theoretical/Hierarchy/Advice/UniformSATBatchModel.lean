import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel

namespace NPOracle.RawSATBatch

open Polynomial

/-- One pair of finite timed generators for all input lengths, with
polynomially many fair bits, queries, and bits in each query. -/
structure UniformTimedSimulator where
  coins : Polynomial Nat
  slots : Polynomial Nat
  queryLength : Polynomial Nat
  query : (input : List Bool) → (Fin (coins.eval input.length) → Bool) →
    Fin (slots.eval input.length) → List Bool
  output : (input : List Bool) → (Fin (coins.eval input.length) → Bool) →
    (Fin (slots.eval input.length) → Bool) → Bool
  before : SATQueryCertificate.Generator
  after : SATQueryCertificate.Generator
  queriesBounded : ∀ word tape i, (query word tape i).length ≤ queryLength.eval word.length
  generate : ∀ word tape, before.generate (beforeInput word tape) = frameWords (List.ofFn (query word tape))
  finish : ∀ word tape answers, after.generate (afterInput word tape answers) = [output word tape answers]

def UniformTimedSimulator.machine (sim : UniformTimedSimulator) : BitOracleTime.Machine :=
  BitOracleAppendInput.machine (replyMachine sim.before) sim.after.machine sim.before.inputBool rfl
    sim.after.inputBool (Equiv.cast sim.after.outputBool)

noncomputable def UniformTimedSimulator.rawTime (sim : UniformTimedSimulator) : Polynomial Nat :=
  replyTime sim.before + sim.after.clock.comp (X + generatorSize sim.before) + C 4 * X + C 2 * generatorSize sim.before + C 11

noncomputable def UniformTimedSimulator.inputTime (sim : UniformTimedSimulator) : Polynomial Nat :=
  sim.rawTime.comp (C 2 * X + C 1 + sim.coins)

def UniformTimedSimulator.value (sim : UniformTimedSimulator) (oracle : List Bool → Bool) (bits : List Bool) : List Bool :=
  sim.after.generate (bits ++ repliesWith oracle sim.before bits)

end NPOracle.RawSATBatch
