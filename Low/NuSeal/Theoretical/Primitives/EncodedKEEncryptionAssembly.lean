import Theoretical.Primitives.EncodedKEEncryptionPrimitives
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit
abbrev gcWidth (Lw known r k fg cg : Nat) := descriptionLength (Lw+known) r k 2 fg cg
abbrev knownWidth (known r : Nat) := known*(1+r)
abbrev calls (Lw r : Nat) := Lw*KE.labelBits r
abbrev senderWidth (keyWidth : Nat) := keyWidth+2
abbrev preparedLength (Lw known r k fg cg keyWidth : Nat) :=
  1+(gcWidth Lw known r k fg cg+(knownWidth known r+calls Lw r*senderWidth keyWidth))
def preparedSeed (Lw known r k fg cg keyWidth : Nat) : Fin (preparedLength Lw known r k fg cg keyWidth) :=
  ⟨0, by unfold preparedLength; omega⟩
def descriptorSlot {Lw known r k fg cg keyWidth : Nat} (j : Fin (gcWidth Lw known r k fg cg)) :
    Fin (preparedLength Lw known r k fg cg keyWidth) :=
  (j.castAdd (knownWidth known r+calls Lw r*senderWidth keyWidth)).natAdd 1
def preparedKnownSlot {Lw known r k fg cg keyWidth : Nat} (j : Fin (knownWidth known r)) :
    Fin (preparedLength Lw known r k fg cg keyWidth) :=
  ((j.castAdd (calls Lw r*senderWidth keyWidth)).natAdd (gcWidth Lw known r k fg cg)).natAdd 1
def preparedSenderSlot {Lw known r k fg cg keyWidth : Nat} (i : Fin (calls Lw r))
    (j : Fin (senderWidth keyWidth)) : Fin (preparedLength Lw known r k fg cg keyWidth) :=
  (((finProdFinEquiv (i,j)).natAdd (knownWidth known r)).natAdd (gcWidth Lw known r k fg cg)).natAdd 1
def prepareCircuit {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) :
    Circuit (inputLength Lw known r keyWidth) (preparedLength Lw known r k fg cg keyWidth) :=
  (Circuit.select (fun _ : Fin 1 => seed Lw known r keyWidth)).fanout
    ((descriptorCircuit f c).fanout ((knownLabelsCircuit Lw known r keyWidth).fanout (senderInputsCircuit Lw known r keyWidth)))
@[simp] theorem prepareCircuit_enable {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (x : Bits (inputLength Lw known r keyWidth)) :
    (prepareCircuit f c).eval x (preparedSeed Lw known r k fg cg keyWidth) = x (seed Lw known r keyWidth) := by
  simp [prepareCircuit, preparedSeed, Fin.append, Fin.addCases]
@[simp] theorem prepareCircuit_descriptor {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (x : Bits (inputLength Lw known r keyWidth)) :
    (prepareCircuit f c).eval x ∘ descriptorSlot = description (optionCode f
      (.image c (readMask x) (Garbling.honestImages (first f) (readTapes x)))) := by
  funext j; simp [prepareCircuit, descriptorSlot, descriptorCircuit_exact, Function.comp_def]
@[simp] theorem prepareCircuit_known {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (x : Bits (inputLength Lw known r keyWidth)) :
    (prepareCircuit f c).eval x ∘ preparedKnownSlot = encodeKnownLabels (fun i =>
      Garbling.labelPairs (readMask x) (readTapes x) (i.natAdd Lw) (readKnown x i)) := by
  funext j; simp [prepareCircuit, preparedKnownSlot, knownLabelsCircuit_eval, Function.comp_def]
@[simp] theorem prepareCircuit_sender {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (x : Bits (inputLength Lw known r keyWidth))
    (i : KE.Calls Lw r) {Code : Type*} (code : Code) :
    (prepareCircuit f c).eval x ∘ preparedSenderSlot i = senderInput (readKeys x (KE.callCoordinates i).1)
      (KE.labelPayload (code,Garbling.labelPairs (readMask x) (readTapes x)) i) := by
  funext j
  simp only [Function.comp_apply, prepareCircuit, Circuit.eval_fanout, preparedSenderSlot,
    Fin.append_right, senderInputsCircuit, Circuit.eval_bundle, Circuit.eval_mapOutput, Equiv.symm_apply_apply]
  exact congrFun (senderInputCircuit_eval i x code) j
theorem prepareCircuit_gates_le {Lw known r k fg cg keyWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (prepareCircuit (keyWidth := keyWidth) f c).gates ≤
      15+((Lw+known)*(2*k))*(3+fg)+GCProgramSerialization.serializationBound (Lw+known) r k fg cg+
      (known*(1+r))*(4+r*8)+((Lw*KE.labelBits r)*(keyWidth+2))*14 := by
  simp only [prepareCircuit, Circuit.gates_fanout, Circuit.gates_select,
    knownLabelsCircuit_gates, senderInputsCircuit_gates, Nat.zero_add]
  have h := descriptorCircuit_gates_le (keyWidth := keyWidth) f c
  omega
end NuSeal.EncodedKEEncryption
