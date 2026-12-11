import Theoretical.Recovery.FinalRecoveryCircuitSource
import Theoretical.Compiler.CompilerSignedPayloadCommonRun
import Theoretical.Recovery.CompiledSourceRecovery

/-! # Actual extraction, dynamic XOR mask, and original final-source checking

One fixed graph consumes ordinary compiler tape, guarded witness, mask, and
source-instance descriptor bits. Neither random compiled code nor source
matrix selects the machine. The extracted candidate is shared with the final
checker, and the emitted vector contains candidate bits and a checked flag.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.FinalRecoveryCircuit
open Compiler CompilerSignedPayload NandArithmetic SourceEncoding SourceCircuitSemantics
open scoped BigOperators
attribute [local irreducible] commonExtractionCircuit SourceCircuitCompiler.commonCircuit

/-- The standard four-NAND XOR is applied once per actual output bit. -/
def xorVector (a : Nat) : Circuit (a + a) a :=
  Circuit.bundle fun i => Circuit.xor.relabel
    (fun j => if j = 0 then i.castAdd a else i.natAdd a)

@[simp] theorem xorVector_eval (a : Nat) (x y : Fin a → Bool) :
    (xorVector a).eval (Fin.append x y) = fun i => x i ^^ y i := by
  funext i
  simp only [xorVector, Circuit.eval_bundle, Circuit.eval_relabel, Circuit.eval_xor]
  change (Fin.append x y (i.castAdd a) ^^ Fin.append x y (i.natAdd a)) = _
  rw [Fin.append_left, Fin.append_right]

@[simp] theorem xorVector_gates (a : Nat) : (xorVector a).gates = 4 * a := by
  simp [xorVector, Nat.mul_comm]

abbrev inputLength {s a m : Nat} (g : EvaluatorGraph s a m) (N D : Nat) :=
  compiledInputLength g N + (a + D)

def inputBits {s a m : Nat} (g : EvaluatorGraph s a m) (N D : Nat)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N)
    (mask : Fin a → Bool) (desc : Fin D → Bool) : Fin (inputLength g N D) → Bool :=
  Fin.append (Fin.append tape w) (Fin.append mask desc)

/-- Public tape and witness are only statically rewired into the common extractor. -/
def maskedCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N D : Nat) :
    Circuit (inputLength g N D) a :=
  (((commonExtractionCircuit g N).relabel (fun i => i.castAdd (a + D))).fanout
    (Circuit.select (fun i => (i.castAdd D).natAdd (compiledInputLength g N)))).comp (xorVector a)

theorem maskedCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N D : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (mask : Fin a → Bool) (desc : Fin D → Bool) :
    (maskedCircuit g N D).eval (inputBits g N D tape w mask desc) =
      fun i => CompiledPublicData.extract g N code tape w i ^^ mask i := by
  unfold maskedCircuit
  simp only [Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_relabel, Circuit.eval_select]
  have he : inputBits g N D tape w mask desc ∘ (fun i => i.castAdd (a + D)) =
      Fin.append tape w := by funext i; simp [inputBits]
  have hm : inputBits g N D tape w mask desc ∘
      (fun i => (i.castAdd D).natAdd (compiledInputLength g N)) = mask := by
    funext i; simp [inputBits]
  rw [he, hm, commonExtractionCircuit_eval g N code, xorVector_eval]

@[simp] theorem maskedCircuit_gates {s a m : Nat} (g : EvaluatorGraph s a m) (N D : Nat) :
    (maskedCircuit g N D).gates = (commonExtractionCircuit g N).gates + 4 * a := by
  simp [maskedCircuit]

/-- Every final-source descriptor has positive public length, even for empty
coefficient dimensions. This supplies a seed, never a trusted constant bit. -/
theorem sourceDescriptionLength_pos (r d t B : Nat) : 0 < sourceDescriptionLength r d t B := by
  change 0 < SourceCircuitCompiler.descriptionLength r d t B
  rw [SourceCircuitCompiler.descriptionLength_polynomial]
  have hp : 4 ≤ SourceCircuit.sourcePad r d t B := by unfold SourceCircuit.sourcePad; omega
  unfold SourceCircuit.inputs
  positivity

/-- Stage one writes precisely descriptor, masked candidate, and internally
synthesized constants; no semantic formatter is supplied to the machine. -/
def checkInputsCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    Circuit (inputLength g N (sourceDescriptionLength r d t B))
      (sourceDescriptionLength r d t B + (SourceEncoding.bitLength r d B + 2)) :=
  let D := sourceDescriptionLength r d t B
  let L := compiledInputLength g N
  let a := SourceEncoding.bitLength r d B
  let seed : Fin (inputLength g N D) :=
    ((⟨0, sourceDescriptionLength_pos r d t B⟩ : Fin D).natAdd a).natAdd L
  (Circuit.select (fun i : Fin D => (i.natAdd a).natAdd L)).fanout
    ((maskedCircuit g N D).fanout (KESelectorCircuit.constants seed))

theorem checkInputsCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N)
    (mask : Fin (SourceEncoding.bitLength r d B) → Bool)
    (desc : Fin (sourceDescriptionLength r d t B) → Bool) :
    (checkInputsCircuit (t := t) g N).eval (inputBits g N _ tape w mask desc) =
      evaluatorInputs desc (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i) := by
  unfold checkInputsCircuit
  simp only [Circuit.eval_fanout, Circuit.eval_select, KESelectorCircuit.constants_eval,
    maskedCircuit_eval g N _ code]
  have hd : inputBits g N (sourceDescriptionLength r d t B) tape w mask desc ∘
      (fun i => (i.natAdd (SourceEncoding.bitLength r d B)).natAdd (compiledInputLength g N)) = desc := by
    funext i
    simp [inputBits]
  rw [hd]
  rfl

/-- The same masked candidate wires feed output and the universal source checker. -/
def recoveryCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    Circuit (inputLength g N (sourceDescriptionLength r d t B))
      (SourceEncoding.bitLength r d B + 1) :=
  (checkInputsCircuit (t := t) g N).comp
    ((Circuit.select secretSlot).fanout (sourceCircuit r d t B))

theorem recoveryCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N)
    (mask : Fin (SourceEncoding.bitLength r d B) → Bool)
    (desc : Fin (sourceDescriptionLength r d t B) → Bool) :
    (recoveryCircuit (t := t) g N).eval (inputBits g N _ tape w mask desc) =
      Fin.append (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i)
        ((sourceCircuit r d t B).eval (evaluatorInputs desc
          (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i))) := by
  rw [recoveryCircuit, Circuit.eval_comp, checkInputsCircuit_eval g N code,
    Circuit.eval_fanout, Circuit.eval_select]
  funext i
  simp [evaluatorInputs, secretSlot, Function.comp_def]

@[simp] theorem recoveryCircuit_gates {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    (recoveryCircuit (t := t) g N).gates =
      (commonExtractionCircuit g N).gates + 4 * SourceEncoding.bitLength r d B + 3 +
        (sourceCircuit r d t B).gates := by
  simp [recoveryCircuit, checkInputsCircuit]

/-- ZMod-two addition is exactly the four-gate dynamic XOR, bit for bit. -/
theorem xor_extract_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (eta : BinaryWord a) :
    (fun i => CompiledPublicData.extract g N code tape w i ^^ bitToBool (eta i)) =
      (fun i => bitToBool ((CompiledSourceRecovery.extract g N code tape w + eta) i)) := by
  funext i
  simp [CompiledSourceRecovery.extract, SourcePaddingCircuit.bitToBool_add]

/-- Exact combined result on every ordinary tape and every guarded witness;
there is no Good, acceptance, isolation, or canonicality assumption. -/
theorem recoveryCircuit_original_eval (N : Nat) (hN : 16 ≤ N) {s m t z : Nat}
    (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (eta : BinaryWord (SourcePaddingCircuit.originalLength N hN))
    (S : Fin t → Fin (N ^ 2) → Int) (hS : BinaryMatrix S) :
    (recoveryCircuit (r := N ^ 2) (d := 256) (t := t) g N).eval
      (inputBits g N _ tape w (fun i => bitToBool (eta i))
        (sourceDescription (d := 256) (generatedSourceParameters N hN).radius
          (generatedSourceParameters N hN).scale S)) =
      Fin.append (fun i => bitToBool ((CompiledSourceRecovery.extract g N code tape w + eta) i))
        (fun _ : Fin 1 => finalSourceCheck (z := z) (generatedSourceParameters N hN) S
          (decode (generatedSourceParameters N hN).radius
            (CompiledSourceRecovery.extract g N code tape w + eta))) := by
  rw [recoveryCircuit_eval g N code, xor_extract_eq]
  have hc : (sourceCircuit (N ^ 2) 256 t (generatedSourceParameters N hN).radius).eval
      (evaluatorInputs (sourceDescription (d := 256) (generatedSourceParameters N hN).radius
        (generatedSourceParameters N hN).scale S)
        (fun i => bitToBool ((CompiledSourceRecovery.extract g N code tape w + eta) i))) =
      (fun _ : Fin 1 => finalSourceCheck (z := z) (generatedSourceParameters N hN) S
        (decode (generatedSourceParameters N hN).radius
          (CompiledSourceRecovery.extract g N code tape w + eta))) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rw [sourceCircuit_finalSourceCheck N hN S hS, toBinaryWord_bitToBool]
  rw [hc]
  rfl

end NuSeal.FinalRecoveryCircuit
