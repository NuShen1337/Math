import Theoretical.Hierarchy.Toda.TodaClockModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.TodaExistential.Timed

open Polynomial Quantifiers BoundedTM2 BitOracleTime

/-- The number and polarity of the blocks are fixed. Their lengths are
polynomials in the length of the original word. -/
inductive Blocks
  | done
  | existsBits (width : Polynomial Nat) (rest : Blocks)
  | forallBits (width : Polynomial Nat) (rest : Blocks)

namespace Blocks

def instantiate (n : Nat) : Blocks → Quantifiers
  | .done => .done
  | .existsBits p tail => .existsBits (p.eval n) (instantiate n tail)
  | .forallBits p tail => .forallBits (p.eval n) (instantiate n tail)

def count : Blocks → Nat
  | .done => 0
  | .existsBits _ tail | .forallBits _ tail => 1 + count tail

noncomputable def inputSize : Blocks → Polynomial Nat
  | .done => 0
  | .existsBits p tail | .forallBits p tail => p + inputSize tail

noncomputable def headerSize : Blocks → Polynomial Nat
  | .done => 0
  | .existsBits p tail | .forallBits p tail => (p + 1 + headerSize tail) + 1

end Blocks

def fixedInput (w : List Bool) := ThresholdEncoding.unary w.length ++ w

structure Description where
  blocks : Blocks
  verifier : Verifier
  clock : Polynomial Nat

namespace Description

variable (D : Description)

def prefixAt (w : List Bool) := D.blocks.instantiate w.length

def width (w : List Bool) := (Word.order (D.prefixAt w)).width

def Total : Prop :=
  ∀ (w : List Bool) (x : Transcript (D.width w)), ∃ b,
    D.verifier.Runs (D.clock.eval w.length) (fixedInput w) x b

noncomputable def accepts (w : List Bool) (a : Assignments (D.prefixAt w)) : Bool :=
  @decide (D.verifier.Runs (D.clock.eval w.length) (fixedInput w) (Word.flat (D.prefixAt w) a) true)
    (Classical.propDecidable _)

def Defines (L : List Bool → Prop) : Prop :=
  D.Total ∧ ∀ w, trueFor (D.prefixAt w) (D.accepts w) = characteristic L w

def matrixAt (w : List Bool) := D.verifier.circuit (fixedInput w) (D.width w) (D.clock.eval w.length)

def word (w : List Bool) := Word.encode (Word.fromCircuit (D.prefixAt w) (D.matrixAt w))

def depthBound := D.blocks.count + 1

noncomputable def space : Polynomial Nat :=
  X + 1 + X + D.blocks.inputSize + D.clock * C (machinePushBound D.verifier.tm) + 1

noncomputable def gates : Polynomial Nat :=
  (D.clock + 1) * (C D.verifier.cellBase + D.space * C D.verifier.cellFactor)

noncomputable def lengthBound : Polynomial Nat :=
  D.blocks.headerSize + D.gates + 2 + (5 + (D.blocks.inputSize + D.gates)) *
    (3 + 7 * D.gates + 2 * (D.gates * C D.verifier.gateMax))

noncomputable def coins : Polynomial Nat := (Word.coinPolynomial D.depthBound).comp D.lengthBound

def query {k : Nat} (w : List Bool) (tape : Transcript k) : List Bool :=
  Word.reduce D.depthBound (D.word w) tape

end Description

def InPH (L : List Bool → Prop) := ∃ D : Description, D.Defines L

end NPOracle.TodaExistential.Timed
