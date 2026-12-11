import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessing
import Theoretical.Transfer.ConstructedPublicTestResources
import Theoretical.Recovery.InnerMatrixShortSolutionExtraction

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Direct search uses the exact scalar relation on the original public input.
The NAND verifier computes Comp from the actual descriptor and public tape,
then checks the supplied signed-word witness. No count estimator occurs. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedOriginalSearchVerifier
open NandArithmetic EncodedOriginalPayload CompilerCompAssembly CompilerCompCircuit

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

abbrev inputWidth := originalPublicWidth g N keyWidth + CompiledPublicData.length g N

def compWire : Fin (commonInputLength g N) → Fin (inputWidth g N keyWidth) :=
  fun i => (EncodedOriginalPublicPreprocessing.originalCompilerInputWire g N keyWidth i).castAdd _

def witnessWire : Fin (CompiledPublicData.length g N) → Fin (inputWidth g N keyWidth) :=
  fun i => i.natAdd (originalPublicWidth g N keyWidth)

def rawInput (p : OriginalPublic g N keyWidth) (w : CompiledPublicData.Witness g N) :
    Bits (inputWidth g N keyWidth) := Fin.append (encodeOriginalPublic g N keyWidth p) w

def verifierInputs : Circuit (inputWidth g N keyWidth)
    (KERelationCircuit.inputs (CompiledPublicStatement.fixedLayout g N)
      (CompiledPublicStatement.fixedKappa g N 0)) :=
  ((statementCircuit g N 0).relabel (compWire g N keyWidth)).fanout
    ((Circuit.select (witnessWire g N keyWidth)).fanout
      (KESelectorCircuit.constants (compWire g N keyWidth (commonSeed g N))))

theorem verifierInputs_eval (p : OriginalPublic g N keyWidth)
    (w : CompiledPublicData.Witness g N) :
    (verifierInputs g N keyWidth).eval (rawInput g N keyWidth p w) =
      KERelationCircuit.rawInputs (CompiledPublicStatement.fixedLayout g N)
        (ConcretePublicModel.statement g N 0 p) w := by
  rw [verifierInputs, Circuit.eval_fanout, Circuit.eval_relabel]
  have hc : rawInput g N keyWidth p w ∘ compWire g N keyWidth = Fin.append p.1.1 p.1.2.1 := by
    simpa only [rawInput, compWire, Function.comp_def, Fin.append_left] using
      EncodedOriginalPublicPreprocessing.originalCompilerInputWire_encode g N keyWidth p
  have hw : rawInput g N keyWidth p w ∘ witnessWire g N keyWidth = w := by
    funext i
    simp [rawInput, witnessWire]
  rw [hc, statementCircuit_eval, Circuit.eval_fanout, Circuit.eval_select, hw,
    KESelectorCircuit.constants_eval]
  rfl

def circuit : Circuit (inputWidth g N keyWidth) 1 :=
  (verifierInputs g N keyWidth).comp (KERelationCircuit.relationCircuit
    (CompiledPublicStatement.fixedLayout g N) (CompiledPublicStatement.fixedKappa g N 0))

theorem circuit_eval (p : OriginalPublic g N keyWidth) (w : CompiledPublicData.Witness g N) :
    (circuit g N keyWidth).eval (rawInput g N keyWidth p w) 0 =
      ConcretePublicModel.verify g N p w := by
  rw [circuit, Circuit.eval_comp, verifierInputs_eval, KERelationCircuit.relationCircuit_eval]
  exact ConcretePublicModel.statement_verify g N 0 p w

theorem circuit_gates : (circuit g N keyWidth).gates =
    (statementCircuit g N 0).gates + 3 +
      (KERelationCircuit.relationCircuit (CompiledPublicStatement.fixedLayout g N)
        (CompiledPublicStatement.fixedKappa g N 0)).gates := by
  simp [circuit, verifierInputs]

/-- The existing codec is complete for every short integer answer, with its
radius bound derived from the exact integer norm, not an efficiency assertion
about an arbitrary Lean function. -/
def encodeInteger (code : Bits s) (z : (g.pinned code).ScalarAnswer N) :
    CompiledPublicData.Witness g N :=
  CompiledPublicData.fromGenerated g N code (KEWitnessEncoding.encodeScalarAnswer g code N z)

theorem encodeInteger_valid (p : OriginalPublic g N keyWidth)
    (z : (g.pinned p.1.1).ScalarAnswer N)
    (hz : (g.pinned p.1.1).RawScalarComp N (List.ofFn p.1.2.1) z) :
    ConcretePublicModel.verify g N p (encodeInteger g N p.1.1 z) = true := by
  unfold ConcretePublicModel.verify CompiledPublicData.verify encodeInteger
  rw [CompiledPublicData.to_from]
  exact KEWitnessEncoding.generatedR_KE_complete g p.1.1 N (List.ofFn p.1.2.1) z hz

/-- An arbitrary legal M solution gives the same validated finite z' format.
This conclusion does not claim matching receiver states or message recovery. -/
theorem every_M_short_solution (code : Bits s) (data : InnerMatrixScheme.Generated.Data g N)
    (v : InnerMatrixScheme.Column (InnerMatrixScheme.Generated.config g N) → Int)
    (hv : (InnerMatrixScheme.matrix (InnerMatrixScheme.Generated.config g N)
      (InnerMatrixScheme.Generated.publish g N code data)).mulVec
        (fun i => (v i : ZMod (InnerMatrixScheme.Generated.config g N).q)) =
      InnerMatrixScheme.target (InnerMatrixScheme.Generated.config g N)
        (InnerMatrixScheme.Generated.publish g N code data))
    (hnorm : InnerMatrixScheme.integerNormSq (InnerMatrixScheme.Generated.config g N) v ≤
      ((InnerMatrixScheme.Generated.config g N).K0 : Int))
    (keys : Fin (CompiledPublicData.length g N) → Bits keyWidth) :
    ConcretePublicModel.verify g N
      ((code, data.1, InnerMatrixScheme.Generated.publish g N code data), keys)
      (encodeInteger g N code (KEWitnessEncoding.unflattenAnswer (g.pinned code) N
        (InnerMatrixScheme.Generated.shortSolutionAnswer g N code v))) = true := by
  apply encodeInteger_valid
  exact InnerMatrixScheme.Generated.every_short_solution_compiler_relation g N code data v hv hnorm

end NuSeal.EncodedOriginalSearchVerifier

#print axioms NuSeal.EncodedOriginalSearchVerifier.circuit_eval
#print axioms NuSeal.EncodedOriginalSearchVerifier.encodeInteger_valid
#print axioms NuSeal.EncodedOriginalSearchVerifier.every_M_short_solution
