import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel

namespace NPOracle.TodaExistential

open ParityIsolation

def negateVerifier {n : Nat} (verify : Transcript n → Bool) : Transcript (StaticParity.arity 1 n) → Bool :=
  StaticParity.verifier (fun _ => verify) (fun bit => !bit 0)

def universalWidth (outer leaf : Nat) : Nat :=
  StaticParity.arity 1 (nextWidth outer (StaticParity.arity 1 leaf))

def universalStep {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : Transcript (universalWidth outer leaf) → Bool :=
  negateVerifier (existentialStep (fun seed candidate => negateVerifier (verify seed candidate)) tape)

inductive Quantifiers where
  | done
  | existsBits (width : Nat) (rest : Quantifiers)
  | forallBits (width : Nat) (rest : Quantifiers)

namespace Quantifiers

def Assignments : Quantifiers → Type
  | .done => Unit
  | .existsBits n rest => Transcript n × Assignments rest
  | .forallBits n rest => Transcript n × Assignments rest

noncomputable def trueFor : (qs : Quantifiers) → (Assignments qs → Bool) → Bool
  | .done, body => body ()
  | .existsBits n rest, body => @decide (∃ x : Transcript n, trueFor rest (fun ys => body (x, ys)) = true) (Classical.propDecidable _)
  | .forallBits n rest, body => @decide (∀ x : Transcript n, trueFor rest (fun ys => body (x, ys)) = true) (Classical.propDecidable _)

def Seed : Quantifiers → Type
  | .done => Unit
  | .existsBits n rest => AmplifiedSeed (Seed rest) n × DoubleTape n
  | .forallBits n rest => AmplifiedSeed (Seed rest) n × DoubleTape n

instance seedFintype : (qs : Quantifiers) → Fintype (Seed qs)
  | .done => inferInstanceAs (Fintype Unit)
  | .existsBits n rest =>
    letI := seedFintype rest
    inferInstanceAs (Fintype (AmplifiedSeed (Seed rest) n × DoubleTape n))
  | .forallBits n rest =>
    letI := seedFintype rest
    inferInstanceAs (Fintype (AmplifiedSeed (Seed rest) n × DoubleTape n))

def witnessWidth : Quantifiers → Nat
  | .done => 0
  | .existsBits n rest => nextWidth n (witnessWidth rest)
  | .forallBits n rest => universalWidth n (witnessWidth rest)

def compile : (qs : Quantifiers) → (Assignments qs → Bool) → Seed qs → Transcript (witnessWidth qs) → Bool
  | .done, body, _, _ => body ()
  | .existsBits _ rest, body, tape, witness =>
    existentialStep (fun innerTape x => compile rest (fun ys => body (x, ys)) innerTape) tape witness
  | .forallBits _ rest, body, tape, witness =>
    universalStep (fun innerTape x => compile rest (fun ys => body (x, ys)) innerTape) tape witness

end Quantifiers

end NPOracle.TodaExistential
