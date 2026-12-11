import Theoretical.Primitives.EncodedReceiverChallengeOriginalContextSourceIO
import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationLaw
import Theoretical.Compiler.CompilerFwdTM2Witness

set_option backward.isDefEq.respectTransparency false

/-! # Original public generation and raw forward witness on one shared tape

The sole input is the unrestricted point, source code, and full fair compiler/M
tape. Static wires feed the actual public generation and Fwd NAND circuits.
Their common compiler tape is never resampled, and every original failure
branch is retained.
-/
noncomputable section
namespace NuSeal.EncodedReceiverChallengeOriginalContext
open EncodedOracleDAG FiniteRealLaw InnerMatrixScheme

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

def rawWidth : Nat := (a+s)+EncodedOriginalPublicGeneration.tapeWidth g N

def outputWidth : Nat :=
  EncodedOriginalPublicGeneration.outputLength g N+CompiledPublicData.length g N

def rawBits (point : Bits a) (code : Bits s)
    (tape : Bits (EncodedOriginalPublicGeneration.tapeWidth g N)) : Bits (rawWidth g N) :=
  Fin.append (Fin.append point code) tape

def publicInputWire : Fin (EncodedOriginalPublicGeneration.sourceIOInputWidth g N) →
    Fin (rawWidth g N) :=
  Fin.addCases (fun i => (i.natAdd a).castAdd (EncodedOriginalPublicGeneration.tapeWidth g N))
    (fun i => i.natAdd (a+s))

def witnessInputWire : Fin (CompilerFwdCircuit.inputLength g N) → Fin (rawWidth g N) :=
  Fin.addCases (Fin.addCases
    (fun i => (i.natAdd a).castAdd (EncodedOriginalPublicGeneration.tapeWidth g N))
    (fun i => (i.castAdd (EncodedOriginalPublicGeneration.keyTapeWidth (Generated.config g N))).natAdd (a+s)))
    (fun i => (i.castAdd s).castAdd (EncodedOriginalPublicGeneration.tapeWidth g N))

theorem publicInputWire_eval (point : Bits a) (code : Bits s)
    (tape : Bits (EncodedOriginalPublicGeneration.tapeWidth g N)) :
    rawBits g N point code tape ∘ publicInputWire g N = Fin.append code tape := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [rawBits, publicInputWire]

theorem witnessInputWire_eval (point : Bits a) (code : Bits s)
    (tape : Bits (EncodedOriginalPublicGeneration.tapeWidth g N)) :
    rawBits g N point code tape ∘ witnessInputWire g N =
      CompilerFwdCircuit.input g N code (EncodedOriginalPublicGeneration.decodeTape g N tape).1 point := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [rawBits, witnessInputWire, CompilerFwdCircuit.input,
        EncodedOriginalPublicGeneration.decodeTape]
  · simp [rawBits, witnessInputWire, CompilerFwdCircuit.input]

/-- The output is the exact public prefix followed by the literal Fwd witness. -/
def generationCircuit : NandArithmetic.Circuit (rawWidth g N) (outputWidth g N) :=
  ((EncodedOriginalPublicGeneration.sourceIOCircuit g N).relabel (publicInputWire g N)).fanout
    ((CompilerFwdCircuit.witnessCircuit g N).relabel (witnessInputWire g N))

def encodeContext (context :
    (Bits s × ConcretePublicModel.Data g N (Generated.Extra g N)) ×
      CompiledPublicData.Witness g N) : Bits (outputWidth g N) :=
  Fin.append (EncodedOriginalPublicGeneration.outputBits g N context.1.1 context.1.2) context.2

theorem generationCircuit_eval (point : Bits a) (code : Bits s)
    (tape : Bits (EncodedOriginalPublicGeneration.tapeWidth g N)) :
    (generationCircuit g N).eval (rawBits g N point code tape) =
      encodeContext g N
        ((code, (EncodedOriginalPublicGeneration.decodeTape g N tape).1,
          Generated.publish g N code (EncodedOriginalPublicGeneration.decodeTape g N tape)),
        CompiledPublicData.witness g N point code (EncodedOriginalPublicGeneration.decodeTape g N tape).1) := by
  rw [generationCircuit, NandArithmetic.Circuit.eval_fanout,
    NandArithmetic.Circuit.eval_relabel, NandArithmetic.Circuit.eval_relabel,
    publicInputWire_eval, witnessInputWire_eval,
    EncodedOriginalPublicGeneration.sourceIOCircuit_eval, CompilerFwdCircuit.witnessCircuit_eval]
  rfl

/-- Exact joint law, so the witness retains its correlation with all public data. -/
theorem generationCircuit_law (point : Bits a) (code : Bits s) :
    (uniform (Bits (EncodedOriginalPublicGeneration.tapeWidth g N))).map
      (fun tape => (generationCircuit g N).eval (rawBits g N point code tape)) =
      (ConcretePublicModel.publicData g N (Generated.metadata g N) code).map
        (fun data => encodeContext g N
          ((code,data), ConcretePublicModel.witness g N (pointEquiv a point) code data)) := by
  simp only [generationCircuit_eval]
  rw [← Generated.jointTape_public g N code, map_map]
  have h := congrArg (fun law => law.map
    (fun data : Generated.Data g N => encodeContext g N
      ((code,data.1,Generated.publish g N code data),
        CompiledPublicData.witness g N point code data.1)))
      (EncodedOriginalPublicGeneration.tape_uniform g N)
  simpa only [map_map, Function.comp_def, ConcretePublicModel.witness,
    CompiledSourceRecovery.witness, pointEquiv, Equiv.coe_fn_mk,
    SourceEncoding.bitToBool_boolToBit] using h

/-- Both classical components are exactly the already proved finite NAND DAGs. -/
theorem generationCircuit_gates :
    (generationCircuit g N).gates =
      (EncodedOriginalPublicGeneration.sourceIOCircuit g N).gates+
      (CompilerFwdCircuit.witnessCircuit g N).gates := by
  simp [generationCircuit]

end NuSeal.EncodedReceiverChallengeOriginalContext
