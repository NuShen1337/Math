import Theoretical.Machines.Circuits.CircuitSATGeneratorTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.SATQueryCertificate

open Turing ThresholdEncoding

structure Query where
  width : Nat
  formula : UnboundedFormula (Fin width)

def read (raw : List Bool) : Option Query := do
  let (n, body) ← readUnary raw
  let (formula, tail) ← readFormula n body.length body
  if tail.isEmpty then some ⟨n,formula⟩ else none

def encode (query : Query) : List Bool :=
  unary query.width ++ encodeFormula query.formula

def assignment (query : Query) (witness : List Bool) : Transcript query.width :=
  fun i => witness[i.val]?.getD false

/-- Use the SAT formula as the only gate, retaining the same variable
positions. The assignment comes from the YES certificate. -/
def verificationInput (query : Query) (witness : List Bool) : List Bool :=
  RawCircuitTM.input (assignment query witness)
    (ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula query.formula))

def checkClock (length : Nat) : Nat := 32*(3*length+5)^2

/-- A single uniform interpreter for the encoded generator field and its
history. Its certified clock refers to its full input bit string. -/
structure Generator where
  machine : FinTM2
  inputBool : machine.Γ machine.k₀ = Bool
  outputBool : machine.Γ machine.k₁ = Bool
  generate : List Bool → List Bool
  clock : Polynomial Nat
  runs : ∀ input, Nonempty (TM2OutputsInTime machine
    (cast (congrArg List inputBool.symm) input)
    (some (cast (congrArg List outputBool.symm) (generate input)))
    (clock.eval input.length))

def frame (program history : List Bool) : List Bool :=
  unary program.length ++ program ++ history

def Generator.query (G : Generator) (program history : List Bool) : List Bool :=
  G.generate (frame program history)

noncomputable def Generator.queryClock (G : Generator) : Polynomial Nat :=
  Polynomial.X + Polynomial.C (StackRunSize.machineBound G.machine) * G.clock

end NPOracle.SATQueryCertificate
