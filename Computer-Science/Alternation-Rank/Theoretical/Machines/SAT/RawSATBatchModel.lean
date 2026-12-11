import Theoretical.Hierarchy.Advice.RawParityAffineAdviceModel
import Theoretical.Machines.SAT.SATQueryCertificateModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Theoretical.Hierarchy.Advice.QueryTapeDispatchModel

namespace NPOracle.RawSATBatch

open BinaryResidue RawParityWitnessVerifierTM SATQueryCertificate

noncomputable def answerBit (word : List Bool) : Bool :=
  @decide (CircuitSATGeneratorTM.SAT word) (Classical.propDecidable _)

def paddedCircuit (width : Nat) (word : List Bool) : BooleanCircuit width :=
  match read word with
  | none => BooleanCircuit.constant width false
  | some q =>
    if h : q.width ≤ width then BooleanCircuit.ofFormula (q.formula.renameInputs fun i => i.castLE h)
    else BooleanCircuit.constant width false

/-- Use the query's own arity when a padded SAT assignment is serialized
as an actual witness for the raw SAT question. -/
def witnessWord (word : List Bool) {width : Nat} (assignment : Transcript width) : List Bool :=
  match read word with
  | none => []
  | some q => (List.ofFn assignment).take q.width

structure RawSimulator (Tape : Type) (slots : Nat) where
  query : List Bool → Tape → Fin slots → List Bool
  output : List Bool → Tape → (Fin slots → Bool) → Bool

def RawSimulator.typed {Tape : Type} {slots : Nat} (sim : RawSimulator Tape slots) (queryWidth : Nat) :
    ParityBatchSimulator Tape queryWidth slots where
  query word tape i := paddedCircuit queryWidth (sim.query word tape i)
  output := sim.output

def frameWords (words : List (List Bool)) : List Bool :=
  ThresholdEncoding.unary words.length ++ words.flatMap fun w => ThresholdEncoding.unary w.length ++ w

def readWordBlocks : Nat → List Bool → Option (List (List Bool))
  | 0, code => if code.isEmpty then some [] else none
  | count + 1, code => do
    let (length, tail) ← ThresholdEncoding.readUnary code
    if length ≤ tail.length then
      let rest ← readWordBlocks count (tail.drop length)
      pure (tail.take length :: rest)
    else none

def readFrameWords (code : List Bool) : Option (List (List Bool)) := do
  let (count, tail) ← ThresholdEncoding.readUnary code
  readWordBlocks count tail

def beforeInput {coins : Nat} (word : List Bool) (tape : Fin coins → Bool) : List Bool :=
  frame word (List.ofFn tape)

def afterInput {coins slots : Nat} (word : List Bool) (tape : Fin coins → Bool) (answer : Fin slots → Bool) : List Bool :=
  frame word (List.ofFn tape ++ List.ofFn answer)

/-- The source SAT algorithm consists of two timed Boolean-tape machines,
with one fixed batch of raw words between them. Neither input of the first
machine contains any answers. -/
structure TimedSimulator (coins slots : Nat) where
  simulator : RawSimulator (Fin coins → Bool) slots
  before : SATQueryCertificate.Generator
  after : SATQueryCertificate.Generator
  queryLength : Polynomial Nat
  queriesBounded : ∀ word tape i, (simulator.query word tape i).length ≤ queryLength.eval word.length
  generate : ∀ word tape, before.generate (beforeInput word tape) = frameWords (List.ofFn (simulator.query word tape))
  finish : ∀ word tape answer, after.generate (afterInput word tape answer) = [simulator.output word tape answer]

inductive Transport where
  | ready (words : List (List Bool)) (reversed : List Bool)
  | sending (pending : List (List Bool)) (reversed : List Bool) (transport : QueryTapeDispatch.State)
  | done (reply : List Bool)

def step (oracle : List Bool → Bool) : Transport → Option Transport
  | .ready [] reversed => some (.done reversed.reverse)
  | .ready (word :: words) reversed => some (.sending words reversed (QueryTapeDispatch.start word))
  | .sending pending reversed (.answered reply) => some (.ready pending (reply :: reversed))
  | .sending pending reversed (.copying config) =>
    (QueryTapeDispatch.step oracle (.copying config)).map (.sending pending reversed)
  | .done _ => none

def transportBound : List (List Bool) → Nat
  | [] => 1
  | word :: rest => 1 + (2 * (word.length + 1) + 1) + 1 + transportBound rest

end NPOracle.RawSATBatch
