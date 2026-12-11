import Theoretical.Transfer.Encoded.EncodedOriginalSearchComplete
import Theoretical.Primitives.EncodedClassicalOriginalPrimitives
import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendFamilies

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Every direct-search operation has genuine classical fair-tape NAND code.
The same source DAG and finite laws are reused by proved law equality with
the classical inclusion. No quantum security assumption is used. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalPrograms
open EncodedOracleDAG FiniteRealLaw ClassicalOracleBackend
open EncodedClassicalOriginalPrimitives

section General
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)
  {outerRT outerST responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)

abbrev Searcher := ClassicalOracleBackend.Primitive
  (EncodedOriginalPayload.originalPublicWidth g N keyWidth) (CompiledPublicData.length g N)

variable (search : Searcher g N keyWidth)

def testImplementation : Implementation (EncodedOriginalSearchPublicT.signature g N keyWidth) := fun _ => search

theorem testImplementation_law_eq : semantics (testImplementation g N keyWidth search) =
    QuantumOracleBackend.semantics (EncodedOriginalSearchPublicT.implementation g N keyWidth
      (QuantumOracleBackend.fromClassical search)) := by
  funext op x
  exact (QuantumOracleBackend.fromClassical_law search x).symm

def regenerationImplementation : Implementation
    (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  | .fairTape => fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)
  | .receiverFirst => receiverFirst ot

theorem regenerationImplementation_law_eq (hcorrect : ot.Correct) :
    semantics (regenerationImplementation g N keyWidth ot) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchRebuild.regenerationImplementation g N keyWidth ot) := by
  funext op x
  cases op with
  | fairTape => exact (fairBits_law _ x).trans (QuantumOracleBackend.fairBits_law _ x).symm
  | receiverFirst =>
    exact (receiverFirst_law ot hcorrect x).trans
      (ot.receiverFirstQuantum_law hcorrect x).symm

def rebuildImplementation : Implementation (EncodedOriginalSearchRebuild.signature g N keyWidth) :=
  sumImplementation (regenerationImplementation g N keyWidth ot) (testImplementation g N keyWidth search)

theorem rebuildImplementation_law_eq (hcorrect : ot.Correct) :
    semantics (rebuildImplementation g N keyWidth ot search) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchRebuild.implementation g N keyWidth ot
        (QuantumOracleBackend.fromClassical search)) := by
  rw [rebuildImplementation, EncodedOriginalSearchRebuild.implementation,
    semantics_sumImplementation, QuantumOracleBackend.semantics_sumImplementation,
    regenerationImplementation_law_eq _ _ _ _ hcorrect, testImplementation_law_eq]

def compileTest : Primitive (EncodedOriginalPayload.originalPublicWidth g N keyWidth) 1 :=
  compiledPrimitive (testImplementation g N keyWidth search) (EncodedOriginalSearchPublicT.circuit g N keyWidth)

theorem compileTest_law_eq (x : Bits (EncodedOriginalPayload.originalPublicWidth g N keyWidth)) :
    (compileTest g N keyWidth search).law x =
      (EncodedOriginalSearchPublicT.compile g N keyWidth (QuantumOracleBackend.fromClassical search)).law x := by
  rw [compileTest, compiledPrimitive_law, testImplementation_law_eq,
    EncodedOriginalSearchPublicT.compile, QuantumOracleBackend.flatCompile_law]

def compileSourceTest : Primitive s 1 :=
  compiledPrimitive (rebuildImplementation g N keyWidth ot search) (EncodedOriginalSearchRebuild.testCircuit g N keyWidth)

theorem compileSourceTest_law_eq (hcorrect : ot.Correct) (x : Bits s) :
    (compileSourceTest g N keyWidth ot search).law x =
      (EncodedOriginalSearchRebuild.compileTest g N keyWidth ot (QuantumOracleBackend.fromClassical search)).law x := by
  rw [compileSourceTest, compiledPrimitive_law, rebuildImplementation_law_eq _ _ _ _ _ hcorrect,
    EncodedOriginalSearchRebuild.compileTest, QuantumOracleBackend.flatCompile_law]
end General

section Original
variable {N : Nat} (hN : 16≤N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {outerRT outerST keyWidth responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : Searcher g N keyWidth)
  (source : Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

def sourceImplementation : Implementation (EncodedOriginalSearchSource.signature (keyWidth := keyWidth) hN g) :=
  sumImplementation (fun _ => source) (rebuildImplementation g N keyWidth ot search)

theorem sourceImplementation_law_eq (hcorrect : ot.Correct) :
    semantics (sourceImplementation hN g ot search source) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchSource.implementation hN g ot
        (QuantumOracleBackend.fromClassical search) (QuantumOracleBackend.fromClassical source)) := by
  funext op x
  cases op with
  | inl op => exact (QuantumOracleBackend.fromClassical_law source x).symm
  | inr op => exact congrFun (congrFun (rebuildImplementation_law_eq g N keyWidth ot search hcorrect) op) x

def trialImplementation : Implementation (EncodedOriginalSearchTrials.signature (keyWidth := keyWidth) hN g) :=
  sumImplementation (fun _ => fairBits
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)))
    (sourceImplementation hN g ot search source)

theorem trialImplementation_law_eq (hcorrect : ot.Correct) :
    semantics (trialImplementation hN g ot search source) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchTrials.implementation hN g ot
        (QuantumOracleBackend.fromClassical search) (QuantumOracleBackend.fromClassical source)) := by
  funext op x
  cases op with
  | inl op => exact (fairBits_law _ x).trans (QuantumOracleBackend.fairBits_law _ x).symm
  | inr op => exact congrFun (congrFun (sourceImplementation_law_eq hN g ot search source hcorrect) op) x

def compileComplete (R : Nat) : Primitive (EncodedOriginalSearchTrials.matrixWidth N)
    (SourcePaddingCircuit.originalLength N hN+1) :=
  compiledPrimitive (trialImplementation hN g ot search source)
    (EncodedOriginalSearchComplete.circuit (keyWidth := keyWidth) hN g R)

theorem compileComplete_law_eq (hcorrect : ot.Correct) (R : Nat)
    (x : Bits (EncodedOriginalSearchTrials.matrixWidth N)) :
    (compileComplete hN g ot search source R).law x =
      (EncodedOriginalSearchComplete.compile hN g ot (QuantumOracleBackend.fromClassical search)
        (QuantumOracleBackend.fromClassical source) R).law x := by
  rw [compileComplete, compiledPrimitive_law, trialImplementation_law_eq _ _ _ _ _ hcorrect,
    EncodedOriginalSearchComplete.compile, QuantumOracleBackend.flatCompile_law]
end Original
end NuSeal.EncodedOriginalSearchClassicalPrograms

#print axioms NuSeal.EncodedOriginalSearchClassicalPrograms.compileTest_law_eq
#print axioms NuSeal.EncodedOriginalSearchClassicalPrograms.compileSourceTest_law_eq
#print axioms NuSeal.EncodedOriginalSearchClassicalPrograms.compileComplete_law_eq
