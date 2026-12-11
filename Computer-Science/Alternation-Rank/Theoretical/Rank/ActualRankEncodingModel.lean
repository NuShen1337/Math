import Theoretical.Machines.Circuits.BooleanCircuitModel
import Theoretical.Machines.Core.EncodedRankVerifierModel

namespace NPOracle.ActualRankEncoding

open ThresholdEncoding (unary readUnary encodeNat readNat encodeFormula readFormula encodeSigns readSigns)

def encodeFields {m : Nat} (field : Fin m → List Bool) : List Bool := (List.finRange m).flatMap field

def readFields : {m : Nat} → {A : Fin m → Type} →
    ((i : Fin m) → List Bool → Option (A i × List Bool)) → List Bool →
      Option (((i : Fin m) → A i) × List Bool)
  | 0, _, _, bits => some ((fun i => i.elim0), bits)
  | m + 1, A, read, bits => do
    let (head, rest) ← read 0 bits
    let (tail, suffix) ← readFields (A := fun i : Fin m => A i.succ) (fun i => read i.succ) rest
    pure (Fin.cons head tail, suffix)

def encodeCircuit {n : Nat} (C : BooleanCircuit n) : List Bool :=
  unary C.gateCount ++ unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i))

def readCircuit (n : Nat) (bits : List Bool) : Option (BooleanCircuit n × List Bool) := do
  let (count, rest) ← readUnary bits
  let (wire, afterWire) ← readUnary rest
  if h : wire < n + count then
    let (gates, suffix) ← readFields (fun (i : Fin count) code => readFormula (n + i.val) code.length code) afterWire
    pure (⟨count, gates, ⟨wire, h⟩⟩, suffix)
  else none

structure Instance where
  queries : Nat
  signs : CertificateVerifier.Signs queries
  localCircuit : (i : Fin queries) → BooleanCircuit i.val
  outputCircuit : BooleanCircuit queries
  threshold : Nat

def encodeInstance (I : Instance) : List Bool :=
  unary I.queries ++ encodeSigns I.signs ++ encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++
    encodeCircuit I.outputCircuit ++ encodeNat I.threshold

def readInstance (bits : List Bool) : Option Instance := do
  let (n, rest) ← readUnary bits
  if 2 * (n * n) ≤ rest.length then
    let signs := readSigns n rest
    let (circuits, afterLocals) ← readFields (fun i : Fin n => readCircuit i.val) (rest.drop (2 * (n * n)))
    let (out, thresholdBits) ← readCircuit n afterLocals
    pure ⟨n, signs, circuits, out, readNat thresholdBits⟩
  else none

def Instance.system (I : Instance) : System I.queries :=
  fun i h => (I.localCircuit i).eval h = true

def Accepts (I : Instance) : Prop :=
  Respects I.signs.graph I.system ∧ RankAtLeast I.signs.graph I.outputCircuit.eval I.system I.threshold

def Language (bits : List Bool) : Prop := ∃ I, readInstance bits = some I ∧ Accepts I

/-- Test every pair of histories on which a local monotonicity condition can
impose a constraint. The wire language rejects nonconforming systems. -/
def respectsBit (I : Instance) : Bool :=
  (List.finRange I.queries).all fun i =>
    (List.finRange (2 ^ i.val)).all fun a =>
      (List.finRange (2 ^ i.val)).all fun b =>
        let p := binaryTranscript i.val a.val
        let q := binaryTranscript i.val b.val
        CertificateVerifier.implies (CertificateVerifier.localTest I.signs i p q)
          (CertificateVerifier.implies ((I.localCircuit i).eval p) ((I.localCircuit i).eval q))

def certifiedBit (I : Instance) (v : Transcript I.queries) : Bool :=
  (List.finRange I.queries).all fun i =>
    CertificateVerifier.implies (v i) ((I.localCircuit i).eval (history v i))

def checkInstance (I : Instance) (bits : List Bool) : Bool :=
  if respectsBit I then
    ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit I) bits
  else false

def checkEncoding (input witness : List Bool) : Bool :=
  match readInstance input with
  | some I => checkInstance I witness
  | none => false

def ofLastBit (I : ThresholdEncoding.Instance) : Instance where
  queries := I.queries + 1
  signs := FinalOutput.extendSigns I.signs
  localCircuit i := Fin.lastCases (BooleanCircuit.ofFormula I.formula) (fun j => BooleanCircuit.constant j.val true) i
  outputCircuit := BooleanCircuit.projection (Fin.last I.queries)
  threshold := I.threshold

def lastBitEncodingBound (n formulaNodes thresholdBits : Nat) : Nat :=
  3 * n + 7 + 2 * ((n + 1) * (n + 1)) + n * (n + 6) + (5 + n) * formulaNodes + thresholdBits

end NPOracle.ActualRankEncoding
