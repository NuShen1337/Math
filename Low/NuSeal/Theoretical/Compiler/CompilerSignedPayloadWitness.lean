import Theoretical.Compiler.CompilerSignedPayloadRawExt
import Theoretical.Compiler.CompiledPublicData

set_option backward.isDefEq.respectTransparency false

/-!
# Connection to the original guarded witness codec

The original KE witness adds one trailing guard bit to the same ordered signed
coefficient payload. Extraction does not inspect that guard. The wire map below
retains the original public prefix and coefficient order without decoding work
inside any machine callback.
-/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler NandArithmetic SourceEncoding

abbrev guardedInputLength {n m : Nat} (p : PinnedProgram n m) (N : Nat) : Nat :=
  p.rawTapeLength N + KEWitnessEncoding.witnessLength (p.compilerParameters N).coefficientCount
    (p.compilerParameters N).radius

theorem payloadLength_eq_original {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    payloadLength p N = KEWitnessEncoding.payloadLength (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius := by
  simp [payloadLength, KEWitnessEncoding.payloadLength, SourceEncoding.bitLength,
    Parameters.coefficientCount]
  ring

def guardedInputMap {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Fin (inputLength p N) → Fin (guardedInputLength p N) :=
  Fin.addCases (fun j => j.castAdd (KEWitnessEncoding.witnessLength
    (p.compilerParameters N).coefficientCount (p.compilerParameters N).radius))
    (fun b => ((Fin.cast (payloadLength_eq_original p N) b).castSucc).natAdd (p.rawTapeLength N))

def guardedInput {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : Fin (p.rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) : Fin (guardedInputLength p N) → Bool :=
  Fin.append tape ω

@[simp] theorem publicInput_guarded {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : Fin (p.rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) :
    publicInput p N (guardedInput p N tape ω ∘ guardedInputMap p N) = tape := by
  funext i
  simp [publicInput, guardedInput, guardedInputMap]

theorem coefficient_guarded_index {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (k : Fin 256)
    (b : Fin (magnitudeWidth (p.compilerParameters N).radius + 1)) :
    Fin.cast (payloadLength_eq_original p N)
      (coefficientBitIndex (p.generatedColumnLayout N i) k b) =
      coefficientBitIndex (KEWitnessEncoding.scalarColumnLayout p N (i,k)) (0 : Fin 1) b := by
  apply Fin.ext
  simp [coefficientBitIndex_val, KEWitnessEncoding.scalarColumnLayout, finProdFinEquiv]
  omega

/-- The decoded scalar array is literally the original witness decoder. -/
theorem scalarInput_guarded {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : Fin (p.rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) :
    scalarInput p N (guardedInput p N tape ω ∘ guardedInputMap p N) =
      KEWitnessEncoding.unflattenAnswer p N (KEWitnessEncoding.decode (p.compilerParameters N).radius ω) := by
  funext ik
  unfold scalarInput decodeWord KEWitnessEncoding.unflattenAnswer KEWitnessEncoding.decode
    SourceEncoding.decode
  congr 1
  funext b
  simp [SourceCircuitSemantics.toBinaryWord, coefficientSlots, guardedInput, guardedInputMap,
    Function.comp_def, coefficientBits, KEWitnessEncoding.payload, coefficient_guarded_index]

/-- The complete extractor now receives the original full guarded witness. -/
def guardedRawExtCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Circuit (guardedInputLength p N) n :=
  (rawExtCircuit p N).relabel (guardedInputMap p N)

theorem guardedRawExtCircuit_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : Fin (p.rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) :
    (guardedRawExtCircuit p N).eval (guardedInput p N tape ω) =
      p.RawScalarExt N (List.ofFn tape)
        (KEWitnessEncoding.unflattenAnswer p N (KEWitnessEncoding.decode (p.compilerParameters N).radius ω)) := by
  rw [guardedRawExtCircuit, Circuit.eval_relabel, rawExtCircuit_eval]
  simp only [rawExtBits, publicInput_guarded, scalarInput_guarded]

/-- Retain exactly the evaluator's secret-input outputs, as its ScalarExt does. -/
def generatedScalarExtCircuit {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    Circuit (guardedInputLength (g.pinned code) N) a :=
  (guardedRawExtCircuit (g.pinned code) N).mapOutput secretSlot

theorem generatedScalarExtCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat)
    (tape : Fin ((g.pinned code).rawTapeLength N) → Bool)
    (ω : KEWitnessEncoding.GeneratedWitness g code N) :
    (generatedScalarExtCircuit g code N).eval (guardedInput (g.pinned code) N tape ω) =
      g.ScalarExt code N (List.ofFn tape) (KEWitnessEncoding.generatedDecode g code N ω) := by
  rw [generatedScalarExtCircuit, Circuit.eval_mapOutput, guardedRawExtCircuit_eval]
  rfl

/-- Fixed public descriptor-independent external lengths from the original
compiled public-data interface. The descriptor itself remains compiled data. -/
abbrev compiledInputLength {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  CompiledPublicData.tapeLength g N + CompiledPublicData.length g N

def compiledInputMap {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) :
    Fin (guardedInputLength (g.pinned code) N) → Fin (compiledInputLength g N) :=
  Fin.addCases
    (fun i => (Fin.cast (CompiledPublicData.tapeLength_eq g N code) i).castAdd
      (CompiledPublicData.length g N))
    (fun i => (Fin.cast (CompiledPublicData.length_eq g N code) i).natAdd
      (CompiledPublicData.tapeLength g N))

def compiledExtractionCircuit {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) : Circuit (compiledInputLength g N) a :=
  (generatedScalarExtCircuit g code N).relabel (compiledInputMap g code N)

/-- No validity premise: even false guards and noncanonical raw coefficients
produce exactly the original CompiledPublicData.extract value. -/
theorem compiledExtractionCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m)
    (code : Fin s → Bool) (N : Nat) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    (compiledExtractionCircuit g code N).eval (Fin.append tape ω) =
      CompiledPublicData.extract g N code tape ω := by
  rw [compiledExtractionCircuit, Circuit.eval_relabel]
  have he : Fin.append tape ω ∘ compiledInputMap g code N =
      guardedInput (g.pinned code) N
        (fun i => tape (Fin.cast (CompiledPublicData.tapeLength_eq g N code) i))
        (CompiledPublicData.toGenerated g N code ω) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, compiledInputMap, Fin.addCases_left, Fin.addCases_right,
        guardedInput, Fin.append_left, Fin.append_right, CompiledPublicData.toGenerated]
  rw [he, generatedScalarExtCircuit_eval]
  have ht : List.ofFn (fun i => tape (Fin.cast (CompiledPublicData.tapeLength_eq g N code) i)) =
      List.ofFn tape := (List.ofFn_congr (CompiledPublicData.tapeLength_eq g N code).symm tape).symm
  rw [ht]
  rfl

end NuSeal.CompilerSignedPayload
