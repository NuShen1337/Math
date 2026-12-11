import Theoretical.Rank.RankHeaderTMModel

namespace NPOracle.GlobalRankEncoding

open ThresholdEncoding (unary encodeSigns readSigns encodeNat readNat)

structure Instance where
  queries : Nat
  signs : CertificateVerifier.Signs queries
  outputCircuit : BooleanCircuit queries
  threshold : Nat

def encodeInstance (I : Instance) : List Bool :=
  unary I.queries ++ encodeSigns I.signs ++ ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold

def readInstance (bits : List Bool) : Option Instance := do
  let h ← RankHeaderTM.readHeader bits
  let (out, threshold) ← ActualRankEncoding.readCircuit h.queries h.circuits
  pure ⟨h.queries, readSigns h.queries h.signs, out, readNat threshold⟩

def Accepts (I : Instance) : Prop :=
  RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) I.threshold

def Language (bits : List Bool) : Prop := ∃ I, readInstance bits = some I ∧ Accepts I

def toActual (I : Instance) : ActualRankEncoding.Instance where
  queries := I.queries
  signs := I.signs
  localCircuit i := BooleanCircuit.constant i.val true
  outputCircuit := I.outputCircuit
  threshold := I.threshold

/-- The compiled instance includes a constant-true local field at every
arity. The circuit and threshold in the input suffix are reused verbatim. -/
def trueField (arity : Nat) : List Bool := [true, false] ++ unary arity ++ [false, false, true]

def trueFields (first count : Nat) : List Bool :=
  (List.finRange count).flatMap fun j => trueField (first + j.val)

def expandedHeader (h : RankHeaderTM.Header) : List Bool :=
  unary h.queries ++ h.signs ++ trueFields 0 h.queries ++ h.circuits

def expand (bits : List Bool) : List Bool := ((RankHeaderTM.readHeader bits).map expandedHeader).getD []

def lengthBound (L : Nat) : Nat := 5 * L

def checkEncoding (input witness : List Bool) : Bool :=
  match readInstance input with
  | none => false
  | some I => ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval (fun _ => true) witness

end NPOracle.GlobalRankEncoding
