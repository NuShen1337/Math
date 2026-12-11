import Theoretical.Circuits.FinalSourceMatrixCircuit

/-! # Ordinary raw-matrix recovery, without a serialized checker descriptor
A single graph consumes tape, guarded witness, mask, matrix entries, and one
irrelevant seed bit. It computes extraction, mask XOR, rows and squared norm.
The constants are synthesized by charged NAND gates from the seed.
-/
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalSourceMatrixCircuit
open Compiler CompilerSignedPayload NandArithmetic SourceEncoding SourceCircuitSemantics
attribute [local irreducible] commonExtractionCircuit circuit

abbrev recoveryInputLength {s a m : Nat} (g : EvaluatorGraph s a m) (N t r : Nat) :=
  FinalRecoveryCircuit.inputLength g N (matrixLength t r + 1)

def recoveryInput {s a m r t : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N)
    (mask : Fin a → Bool) (S : Fin t → Fin r → Int) :
    Fin (recoveryInputLength g N t r) → Bool :=
  FinalRecoveryCircuit.inputBits g N _ tape w mask (Fin.append (matrixBits S) (fun _ => false))

/-- Matrix slots are only direct row-major wires. No source-dependent code is built. -/
def checkInputsCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat) :
    Circuit (recoveryInputLength g N t r) (inputs r d t B) :=
  let D := matrixLength t r + 1
  let L := compiledInputLength g N
  let a := SourceEncoding.bitLength r d B
  let seed : Fin (recoveryInputLength g N t r) :=
    (((Fin.last (matrixLength t r)).natAdd a).natAdd L)
  (Circuit.select (fun i : Fin (matrixLength t r) => ((i.castAdd 1).natAdd a).natAdd L)).fanout
    ((FinalRecoveryCircuit.maskedCircuit g N D).fanout (KESelectorCircuit.constants seed))

theorem checkInputsCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (mask : Fin (SourceEncoding.bitLength r d B) → Bool)
    (S : Fin t → Fin r → Int) :
    (checkInputsCircuit (t := t) g N).eval (recoveryInput g N tape w mask S) =
      rawInputs S (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i) := by
  unfold checkInputsCircuit recoveryInput
  simp only [Circuit.eval_fanout, Circuit.eval_select, KESelectorCircuit.constants_eval,
    FinalRecoveryCircuit.maskedCircuit_eval g N _ code]
  have hd : FinalRecoveryCircuit.inputBits g N (matrixLength t r + 1) tape w mask
      (Fin.append (matrixBits S) (fun _ => false)) ∘
      (fun i => ((i.castAdd 1).natAdd (SourceEncoding.bitLength r d B)).natAdd
        (compiledInputLength g N)) = matrixBits S := by
    funext i
    simp [FinalRecoveryCircuit.inputBits]
  rw [hd]
  rfl

/-- Candidate wires are shared with output and the real raw-matrix checker. -/
def recoveryCircuit {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F : Nat) :
    Circuit (recoveryInputLength g N t r) (SourceEncoding.bitLength r d B + 1) :=
  (checkInputsCircuit (t := t) g N).comp
    ((Circuit.select (fun i => (i.castAdd 2).natAdd (matrixLength t r))).fanout
      (circuit r d t B F))

theorem recoveryCircuit_eval {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (mask : Fin (SourceEncoding.bitLength r d B) → Bool)
    (S : Fin t → Fin r → Int) :
    (recoveryCircuit (t := t) g N F).eval (recoveryInput g N tape w mask S) =
      Fin.append (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i)
        ((circuit r d t B F).eval (rawInputs S
          (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i))) := by
  rw [recoveryCircuit, Circuit.eval_comp, checkInputsCircuit_eval g N code,
    Circuit.eval_fanout, Circuit.eval_select]
  have hc : rawInputs S (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i) ∘
      (fun i => (i.castAdd 2).natAdd (matrixLength t r)) =
      (fun i => CompiledPublicData.extract g N code tape w i ^^ mask i) := by
    funext i
    simp [rawInputs, SourceCircuit.rawInputs]
  rw [hc]

@[simp] theorem recoveryCircuit_gates {s m r d t B : Nat}
    (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N F : Nat) :
    (recoveryCircuit (t := t) g N F).gates =
      (commonExtractionCircuit g N).gates + 4 * SourceEncoding.bitLength r d B + 3 +
        (circuit r d t B F).gates := by
  simp [recoveryCircuit, checkInputsCircuit]

/-- Exact combined result on every ordinary tape and guarded witness. The only
source input is its binary matrix, never a checker-code serialization. -/
theorem recoveryCircuit_original_eval (N : Nat) (hN : 16 ≤ N) {s m t z : Nat}
    (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (eta : BinaryWord (SourcePaddingCircuit.originalLength N hN))
    (S : Fin t → Fin (N ^ 2) → Int) (hS : BinaryMatrix S) :
    (recoveryCircuit (r := N ^ 2) (d := 256) (t := t) g N
      (generatedSourceParameters N hN).scale).eval
      (recoveryInput g N tape w (fun i => bitToBool (eta i)) S) =
      Fin.append (fun i => bitToBool ((CompiledSourceRecovery.extract g N code tape w + eta) i))
        (fun _ : Fin 1 => finalSourceCheck (z := z) (generatedSourceParameters N hN) S
          (decode (generatedSourceParameters N hN).radius
            (CompiledSourceRecovery.extract g N code tape w + eta))) := by
  rw [recoveryCircuit_eval g N _ code, FinalRecoveryCircuit.xor_extract_eq]
  have hc : (circuit (N ^ 2) 256 t (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale).eval
      (rawInputs S (fun i => bitToBool ((CompiledSourceRecovery.extract g N code tape w + eta) i))) =
      (fun _ : Fin 1 => finalSourceCheck (z := z) (generatedSourceParameters N hN) S
        (decode (generatedSourceParameters N hN).radius
          (CompiledSourceRecovery.extract g N code tape w + eta))) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rw [circuit_finalSourceCheck N hN S hS, toBinaryWord_bitToBool]
  rw [hc]
  rfl

end NuSeal.FinalSourceMatrixCircuit
