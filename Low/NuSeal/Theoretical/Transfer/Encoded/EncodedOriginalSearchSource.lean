import Theoretical.Transfer.Encoded.EncodedOriginalSearchReduction
import Theoretical.Transfer.Encoded.EncodedOriginalSearchRebuild
import Theoretical.Source.SourceProgramSerializationSourceMachineOriginal

/-! The source matrix, sampled affine hash, and mask are ordinary input. The
actual source serializer, one native source call, complete public regeneration,
and one direct search call produce the retained checked-recovery input. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchSource
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {outerRT outerST keyWidth responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)

abbrev SourcePrimitive := QuantumOracleBackend.Primitive
  (SourcePaddingCircuit.originalDescriptorLength N hN) s

def typedSourceIO (source : SourcePrimitive hN (s := s))
    (c : SourcePaddingCircuit.originalExecutable N hN) : FiniteRealLaw (Bits s) :=
  source.law c.serialize.bits

def sourceSignature := EncodedExtractionController.hSignature
  (SourcePaddingCircuit.originalDescriptorLength N hN) s

def signature := sumSignature (sourceSignature hN (s := s))
  (EncodedOriginalSearchRebuild.signature g N keyWidth)

def circuit : Circuit (signature (keyWidth := keyWidth) hN g)
    (SourceProgramSerialization.compactSourceDataLength (N^2) (N^2)
      (SourcePaddingCircuit.originalLength N hN))
    (originalPublicWidth g N keyWidth + CompiledPublicData.length g N) :=
  (Circuit.ofNand (SourceProgramSerialization.compactSourceGenerator
    (N^2) 256 (N^2) (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale)).comp
    (((Circuit.oracle (σ := sourceSignature hN (s := s)) ()).inl
      (EncodedOriginalSearchRebuild.signature g N keyWidth)).comp
      ((EncodedOriginalSearchRebuild.witnessCircuit g N keyWidth).inr (sourceSignature hN (s := s))))

def implementation (source : SourcePrimitive hN (s := s)) :
    QuantumOracleBackend.Implementation (signature (keyWidth := keyWidth) hN g) :=
  QuantumOracleBackend.sumImplementation (fun _ => source)
    (EncodedOriginalSearchRebuild.implementation g N keyWidth ot search)

def encodeOutput
    (out : PublicSourceReduction.Output (Bits s)
      (ConcretePublicModel.Data g N (InnerMatrixScheme.Generated.Extra g N))
      (Bits keyWidth) (CompiledPublicData.length g N)) :=
  EncodedOriginalSearchRebuild.encodeRebuilt g N keyWidth out.1 out.2

attribute [local irreducible] SourceProgramSerialization.compactSourceGenerator
  SourceProgramSerialization.sourceGenerator EncodedOriginalSearchRebuild.witnessCircuit
  SourcePaddingCircuit.code UniversalNand.Code.serialize

theorem circuit_law (source : SourcePrimitive hN (s := s)) (hcorrect : ot.Correct)
    (a : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    (circuit (keyWidth := keyWidth) hN g).eval
      (QuantumOracleBackend.semantics (implementation hN g ot search source))
      (SourceProgramSerialization.compactSourceDataBits a hash mask) =
    (EncodedOriginalSearchReduction.sourceLaw hN g (typedSourceIO hN source)
      (ot.toOT hcorrect).first search.law a hash mask).map (encodeOutput (keyWidth := keyWidth) hN g) := by
  rw [circuit, Circuit.eval_comp, Circuit.eval_ofNand, FiniteRealLaw.pure_bind,
    SourceProgramSerialization.compactSourceGenerator_description, Circuit.eval_comp]
  simp only [implementation, QuantumOracleBackend.semantics_sumImplementation,
    Circuit.eval_inl, Circuit.eval_inr, leftSemantics_sum, rightSemantics_sum, Circuit.eval_oracle]
  rw [EncodedOriginalSearchRebuild.implementation_semantics _ _ _ _ _ hcorrect]
  change (source.law (SourcePaddingCircuit.originalDescription N hN (.source a hash mask))).bind
    (fun code => (EncodedOriginalSearchRebuild.witnessCircuit g N keyWidth).eval
      (EncodedOriginalSearchRebuild.semantics g N keyWidth (ot.toOT hcorrect) search.law) code) = _
  simp_rw [EncodedOriginalSearchRebuild.witnessCircuit_law]
  apply eq_of_expect_eq
  intro f
  simp only [EncodedOriginalSearchReduction.sourceLaw, regenerateView, expect_map, expect_joint,
    expect_bind, typedSourceIO, encodeOutput]
  rfl

end NuSeal.EncodedOriginalSearchSource

#print axioms NuSeal.EncodedOriginalSearchSource.circuit_law
