import Theoretical.Primitives.EncodedKEEncryptionPrepare

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Physical NAND label selection and the exact two-bit sender payloads. -/
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit
open scoped BigOperators

theorem encodeLabel_eq_append {r : Nat} (label : KE.Label r) :
    KE.encodeLabel label = Fin.append (fun _ : Fin 1 => label.1) label.2 := by
  funext j
  refine Fin.addCases (fun z => ?_) (fun t => ?_) j
  · have hz : z = 0 := Subsingleton.elim _ _
    subst z
    change Fin.cases label.1 label.2 (Fin.cast (Nat.add_comm 1 r) (Fin.castAdd r (0 : Fin 1))) = label.1
    have h : Fin.cast (Nat.add_comm 1 r) (Fin.castAdd r (0 : Fin 1)) = (0 : Fin (r+1)) := Fin.ext rfl
    rw [h]
    rfl
  · simp [KE.encodeLabel]
def selectedLabelCircuit {Lw known r keyWidth : Nat} (i : Fin (Lw+known))
    (choice : Fin (inputLength Lw known r keyWidth)) :
    Circuit (inputLength Lw known r keyWidth) (1+r) :=
  ((Circuit.select (fun j : Fin 2 => if j = 0 then choice else maskSlot r keyWidth i)).comp
    Circuit.xor).fanout (Circuit.bundle fun t : Fin r => Circuit.mux.relabel
      (fun j => if j = 0 then choice else if j = 1 then tapeSlot keyWidth i true t else tapeSlot keyWidth i false t))
theorem selectedLabelCircuit_eval {Lw known r keyWidth : Nat} (i : Fin (Lw+known))
    (choice : Fin (inputLength Lw known r keyWidth)) (x : Bits (inputLength Lw known r keyWidth)) :
    (selectedLabelCircuit i choice).eval x =
      KE.encodeLabel (Garbling.labelPairs (readMask x) (readTapes x) i (x choice)) := by
  rw [encodeLabel_eq_append]
  simp only [selectedLabelCircuit, Circuit.eval_fanout, Circuit.eval_comp, Circuit.eval_select]
  apply congrArg₂ Fin.append
  · funext j
    simp [Function.comp_def, Garbling.labelPairs, readMask]
  · funext j
    simp only [Circuit.eval_bundle, Circuit.eval_relabel, Circuit.eval_mux, Function.comp_apply]
    simp only [↓reduceIte, one_ne_zero]
    change (if x choice then x (tapeSlot keyWidth i true j) else x (tapeSlot keyWidth i false j)) = _
    cases h : x choice <;> rfl
@[simp] theorem selectedLabelCircuit_gates {Lw known r keyWidth : Nat} (i : Fin (Lw+known))
    (choice : Fin (inputLength Lw known r keyWidth)) :
    (selectedLabelCircuit i choice).gates = 4+r*8 := by simp [selectedLabelCircuit]
def pairLabelCircuit {Lw known r keyWidth : Nat} (i : Fin (Lw+known)) (b : Bool) :
    Circuit (inputLength Lw known r keyWidth) (1+r) :=
  (((constant (width := 1) b).fanout (Circuit.select (fun _ : Fin 1 => maskSlot r keyWidth i))).comp
    Circuit.xor).fanout (Circuit.select (tapeSlot keyWidth i b))
theorem pairLabelCircuit_eval {Lw known r keyWidth : Nat} (i : Fin (Lw+known)) (b : Bool)
    (x : Bits (inputLength Lw known r keyWidth)) :
    (pairLabelCircuit i b).eval x = KE.encodeLabel (Garbling.labelPairs (readMask x) (readTapes x) i b) := by
  rw [encodeLabel_eq_append]
  simp only [pairLabelCircuit, Circuit.eval_fanout, Circuit.eval_comp, constant_eval, Circuit.eval_select]
  apply congrArg₂ Fin.append
  · funext j
    simp [Garbling.labelPairs, readMask, Fin.append, Fin.addCases]
  · rfl
@[simp] theorem pairLabelCircuit_gates {Lw known r keyWidth : Nat} (i : Fin (Lw+known)) (b : Bool) :
    (pairLabelCircuit (r := r) (keyWidth := keyWidth) i b).gates = 7 := by simp [pairLabelCircuit]
def knownLabelsCircuit (Lw known r keyWidth : Nat) : Circuit (inputLength Lw known r keyWidth) (known*(1+r)) :=
  Circuit.bundle fun p => (selectedLabelCircuit ((finProdFinEquiv.symm p).1.natAdd Lw)
    (knownSlot Lw r keyWidth (finProdFinEquiv.symm p).1)).mapOutput (fun _ => (finProdFinEquiv.symm p).2)
def encodeKnownLabels {known r : Nat} (labels : Fin known → KE.Label r) : Bits (known*(1+r)) :=
  fun p => KE.encodeLabel (labels (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
theorem knownLabelsCircuit_eval {Lw known r keyWidth : Nat} (x : Bits (inputLength Lw known r keyWidth)) :
    (knownLabelsCircuit Lw known r keyWidth).eval x = encodeKnownLabels (fun i =>
      Garbling.labelPairs (readMask x) (readTapes x) (i.natAdd Lw) (readKnown x i)) := by
  funext p
  simp [knownLabelsCircuit, selectedLabelCircuit_eval, encodeKnownLabels, readKnown]
@[simp] theorem knownLabelsCircuit_gates (Lw known r keyWidth : Nat) :
    (knownLabelsCircuit Lw known r keyWidth).gates = (known*(1+r))*(4+r*8) := by
  simp [knownLabelsCircuit]
def payloadCircuit {Lw known r keyWidth : Nat} (i : KE.Calls Lw r) (b : Bool) :
    Circuit (inputLength Lw known r keyWidth) 1 :=
  (pairLabelCircuit ((KE.callCoordinates i).1.castAdd known) b).mapOutput (fun _ => (KE.callCoordinates i).2)
def senderInputCircuit {Lw known r keyWidth : Nat} (i : KE.Calls Lw r) :
    Circuit (inputLength Lw known r keyWidth) (keyWidth+2) :=
  (Circuit.select (keySlot known r (KE.callCoordinates i).1)).fanout
    ((payloadCircuit i false).fanout (payloadCircuit i true))
def senderInput {keyWidth : Nat} (key : Bits keyWidth) (payload : Bool → Bool) : Bits (keyWidth+2) :=
  Fin.append key (fun j : Fin 2 => payload (j.val == 1))
theorem senderInputCircuit_eval {Lw known r keyWidth : Nat} (i : KE.Calls Lw r)
    (x : Bits (inputLength Lw known r keyWidth)) {Code : Type*} (code : Code) :
    (senderInputCircuit i).eval x = senderInput (readKeys x (KE.callCoordinates i).1)
      (KE.labelPayload (code,Garbling.labelPairs (readMask x) (readTapes x)) i) := by
  simp only [senderInputCircuit, Circuit.eval_fanout, Circuit.eval_select, senderInput]
  apply congrArg₂ Fin.append
  · rfl
  · funext j
    fin_cases j <;> simp [payloadCircuit, pairLabelCircuit_eval, KE.labelPayload,
      Fin.append, Fin.addCases]
@[simp] theorem senderInputCircuit_gates {Lw known r keyWidth : Nat} (i : KE.Calls Lw r) :
    (senderInputCircuit (known := known) (keyWidth := keyWidth) i).gates = 14 := by
  simp [senderInputCircuit, payloadCircuit]
def senderInputsCircuit (Lw known r keyWidth : Nat) :
    Circuit (inputLength Lw known r keyWidth) ((Lw*KE.labelBits r)*(keyWidth+2)) :=
  Circuit.bundle fun p => (senderInputCircuit (finProdFinEquiv.symm p).1).mapOutput (fun _ => (finProdFinEquiv.symm p).2)
@[simp] theorem senderInputsCircuit_gates (Lw known r keyWidth : Nat) :
    (senderInputsCircuit Lw known r keyWidth).gates = ((Lw*KE.labelBits r)*(keyWidth+2))*14 := by
  simp [senderInputsCircuit, Nat.mul_comm]
def ciphertextLength (Lw known r codeWidth responseWidth : Nat) :=
  codeWidth+(known*(1+r)+(Lw*KE.labelBits r)*responseWidth)
def encodeCiphertext {Lw known r codeWidth responseWidth : Nat}
    (ct : KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)) :
    Bits (ciphertextLength Lw known r codeWidth responseWidth) :=
  Fin.append ct.1.1 (Fin.append (encodeKnownLabels ct.1.2)
    (fun p => ct.2 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
end NuSeal.EncodedKEEncryption
