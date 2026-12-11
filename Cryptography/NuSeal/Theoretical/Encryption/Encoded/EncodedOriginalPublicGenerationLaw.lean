import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationCircuit

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Full fair-bit source interface and exact original publicData law

All outputs below are computed by NAND gates and static wire routing. The
mathematical decoder only states what those emitted ordinary bits represent.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicGeneration
open InnerMatrixScheme EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly
open FiniteRealLaw NandArithmetic

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

def sourceIOInputWidth : Nat := s+tapeWidth g N

def sourceIOInputWire : Fin (inputLength g N) → Fin (sourceIOInputWidth g N) :=
  Fin.cast (Nat.add_assoc s (CompiledPublicData.tapeLength g N) (keyTapeWidth (Generated.config g N)))

theorem sourceIOInputWire_eval (code : Bits s) (tape : Bits (tapeWidth g N)) :
    Fin.append code tape ∘ sourceIOInputWire g N = rawInput g N code (decodeTape g N tape) := by
  unfold rawInput
  rw [Fin.append_assoc]
  change _ = Fin.append code (encodeTape g N (decodeTape g N tape)) ∘ sourceIOInputWire g N
  rw [encodeTape_decode]

/-- Runtime source bits followed by one complete fixed-length fair random tape. -/
def sourceIOCircuit : Circuit (sourceIOInputWidth g N) (outputLength g N) :=
  (circuit g N).relabel (sourceIOInputWire g N)

theorem sourceIOCircuit_eval (code : Bits s) (tape : Bits (tapeWidth g N)) :
    (sourceIOCircuit g N).eval (Fin.append code tape) =
      outputBits g N code ((decodeTape g N tape).1, Generated.publish g N code (decodeTape g N tape)) := by
  rw [sourceIOCircuit, Circuit.eval_relabel, sourceIOInputWire_eval, circuit_eval]

def decodeOutputCode (bits : Bits (outputLength g N)) : Bits s :=
  fun i => bits ((i.castAdd (CompiledPublicData.tapeLength g N)).castAdd
    (publicWidth (Generated.config g N)))

def decodeOutputData (bits : Bits (outputLength g N)) :
    ConcretePublicModel.Data g N (Generated.Extra g N) :=
  ((fun i => bits ((i.natAdd s).castAdd (publicWidth (Generated.config g N)))),
    decodePublic (Generated.config g N) (fun i => bits (i.natAdd (commonInputLength g N))))

@[simp] theorem decodeOutputCode_encode (code : Bits s)
    (data : ConcretePublicModel.Data g N (Generated.Extra g N)) :
    decodeOutputCode g N (outputBits g N code data) = code := by
  funext i
  simp [decodeOutputCode, outputBits]
  exact Fin.append_left code data.1 i

@[simp] theorem decodeOutputData_encode (code : Bits s)
    (data : ConcretePublicModel.Data g N (Generated.Extra g N)) :
    decodeOutputData g N (outputBits g N code data) = data := by
  simp [decodeOutputData, outputBits, decodePublic_encodePublic _ (Generated.config_fits g N)]

/-- Equality of the actual bit-output laws, retaining the source code and tape. -/
theorem sourceIOCircuit_encoded_law (code : Bits s) :
    (uniform (Bits (tapeWidth g N))).map
      (fun tape => (sourceIOCircuit g N).eval (Fin.append code tape)) =
      (ConcretePublicModel.publicData g N (Generated.metadata g N) code).map (outputBits g N code) := by
  simp only [sourceIOCircuit_eval]
  rw [← Generated.jointTape_public g N code, map_map]
  have h := congrArg (fun law => law.map
    (fun data : Generated.Data g N => outputBits g N code (data.1, Generated.publish g N code data)))
      (tape_uniform g N)
  simpa only [map_map, Function.comp_def] using h

/-- Exact original publicData regeneration, for every source and every tape outcome. -/
theorem sourceIOCircuit_law (code : Bits s) :
    (uniform (Bits (tapeWidth g N))).map
      (fun tape => decodeOutputData g N ((sourceIOCircuit g N).eval (Fin.append code tape))) =
      ConcretePublicModel.publicData g N (Generated.metadata g N) code := by
  have h := congrArg (fun law => law.map (decodeOutputData g N)) (sourceIOCircuit_encoded_law g N code)
  simp only [map_map, Function.comp_def, decodeOutputData_encode] at h
  exact h.trans (map_id _)

/-- The generator exposes no extra secret data while retaining all public fields. -/
theorem sourceIOCircuit_code (code : Bits s) (tape : Bits (tapeWidth g N)) :
    decodeOutputCode g N ((sourceIOCircuit g N).eval (Fin.append code tape)) = code := by
  rw [sourceIOCircuit_eval, decodeOutputCode_encode]

end NuSeal.EncodedOriginalPublicGeneration
