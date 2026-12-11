import Theoretical.Recovery.EncodedOriginalRecoveryWitness
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumSource
import Theoretical.Source.SourceProgramSerializationSourceMachineOriginal
import Theoretical.Circuits.FiniteMainMachineTest

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Runtime source matrices and sampled isolation data are serialized by the
actual original NAND generator. One supplied raw source-iO quantum program
receives that serialization; no semantic code lookup enters the implementation. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalRecoverySource
open EncodedOracleDAG FiniteRealLaw EncodedOriginalPayload
open EncodedOriginalQuantumPrograms

abbrev Bits := EncodedOracleDAG.Bits

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

/-- The raw accepted source primitive is data, with its actual finite gate list. -/
abbrev SourcePrimitive := QuantumOracleBackend.Primitive
  (SourcePaddingCircuit.originalDescriptorLength N hN) s

/-- Typed source iO merely supplies the exact original executable serialization. -/
def typedSourceIO (source : SourcePrimitive hN (s := s))
    (c : SourcePaddingCircuit.originalExecutable N hN) : FiniteRealLaw (Bits s) :=
  source.law c.serialize.bits

def sourceSignature := EncodedExtractionController.hSignature
  (SourcePaddingCircuit.originalDescriptorLength N hN) s

def rebuildSignature := sumSignature
  (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  (EncodedOriginalControllerResources.signature g N r k fg keyWidth codeWidth responseWidth dWidth)

def signature := sumSignature (sourceSignature hN (s := s))
  (rebuildSignature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
    (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g)

/-- One actual source assembler, followed by one source-iO call and one rebuild. -/
def circuit {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) :
    Circuit (signature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g)
      (SourceProgramSerialization.compactSourceDataLength (N^2) (N^2)
        (SourcePaddingCircuit.originalLength N hN))
      (originalPublicWidth g N keyWidth+ConcreteKEExtraction.L g N) :=
  (Circuit.ofNand (SourceProgramSerialization.compactSourceGenerator
    (N^2) 256 (N^2) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale)).comp
    (((Circuit.oracle (σ := sourceSignature hN (s := s)) ()).inl
      (rebuildSignature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g)).comp
      ((EncodedOriginalRecoveryWitness.rebuildCircuit (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
        g N imageOT a0 (N+2) ha (by omega)).inr (sourceSignature hN (s := s))))

def implementation (source : SourcePrimitive hN (s := s)) :
    QuantumOracleBackend.Implementation
      (signature (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g) :=
  QuantumOracleBackend.sumImplementation (fun _ => source)
    (QuantumOracleBackend.sumImplementation p.sourceImplementation p.implementation)

def algorithms {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : SourcePrimitive hN (s := s)) (hcorrect : p.outer.Correct)
    (imageOT : CircuitOT r k fg ImageST ImageResponse) :=
  OriginalAlgorithms.build N hN g (typedSourceIO hN source) (p.outer.toOT hcorrect) imageOT
    (fun C => p.gcIO.law (GarblingCircuit.description C))
    (EncodedOriginalPublicT.typedH g N p.adversary.law)
    (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) g N p.rawDecode)

/-- Original regeneration output, retaining source code and every rebuilt field. -/
def encodeOutput
    (out : PublicSourceReduction.Output (Bits s)
      (ConcretePublicModel.Data g N (InnerMatrixScheme.Generated.Extra g N))
      (Bits keyWidth) (CompiledPublicData.length g N)) :
    Bits (originalPublicWidth g N keyWidth+ConcreteKEExtraction.L g N) :=
  EncodedOriginalRecoveryWitness.encodeRebuilt g N out.1 out.2

attribute [local irreducible] SourceProgramSerialization.compactSourceGenerator
  SourceProgramSerialization.sourceGenerator EncodedOriginalRecoveryWitness.rebuildCircuit
  EncodedSourceIORegeneration.sourceTest SourcePaddingCircuit.code
  UniversalNand.Code.serialize

/-- Exact machineSourceLaw on all source instances, full hash tapes and masks. -/
theorem circuit_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : SourcePrimitive hN (s := s)) (hcorrect : p.outer.Correct)
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (a : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g imageOT a0 ha).eval
        (QuantumOracleBackend.semantics (implementation hN g p source))
        (SourceProgramSerialization.compactSourceDataBits a hash mask) =
    ((algorithms hN g p source hcorrect imageOT).machineSourceLaw a0 ha a hash mask).map
      (encodeOutput hN g) := by
  rw [circuit, Circuit.eval_comp, Circuit.eval_ofNand, FiniteRealLaw.pure_bind,
    SourceProgramSerialization.compactSourceGenerator_description, Circuit.eval_comp]
  simp only [implementation, QuantumOracleBackend.semantics_sumImplementation,
    Circuit.eval_inl, Circuit.eval_inr, leftSemantics_sum, rightSemantics_sum,
    Circuit.eval_oracle]
  rw [Programs.sourceImplementation_semantics _ hcorrect,
    Programs.implementation_semantics _ hcorrect]
  change (source.law (SourcePaddingCircuit.originalDescription N hN (.source a hash mask))).bind
    (fun code => (EncodedOriginalRecoveryWitness.rebuildCircuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
      g N imageOT a0 (N+2) ha (by omega)).eval
        (EncodedOriginalRecoveryWitness.semantics g N (p.outer.toOT hcorrect)
          p.gcIO.law p.adversary.law p.rawDecode) code) = _
  simp_rw [EncodedOriginalRecoveryWitness.rebuildCircuit_law]
  rw [FiniteMain.Algorithms.machineSourceLaw_eq]
  apply eq_of_expect_eq
  intro test
  simp only [algorithms, OriginalAlgorithms.build, FiniteMain.Algorithms.sourceLaw,
    FiniteMain.Algorithms.rebuild, regenerateView, expect_map, expect_joint, expect_bind,
    typedSourceIO, encodeOutput]
  simp only [SourcePaddingCircuit.originalDescription, SourcePaddingCircuit.description,
    SourcePaddingCircuit.originalCompiler, SourcePaddingCircuit.compiler,
    FiniteMain.Algorithms.publicData, FiniteMain.Algorithms.experiment,
    FiniteMain.Algorithms.probes, EncodedOriginalPublicT.experiment,
    EncodedOriginalPublicT.probes]
  rfl

/-- Actual finite gate program for the whole source-descriptor/recovery stage. -/
def compile {ImageST ImageResponse : Type*}
    (source : SourcePrimitive hN (s := s)) (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) :=
  QuantumOracleBackend.flatCompile (implementation hN g p source)
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g imageOT a0 ha)

theorem compile_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (source : SourcePrimitive hN (s := s)) (hcorrect : p.outer.Correct)
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (ha : 0<a0) (a : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    (compile hN g p source imageOT a0 ha).law
      (SourceProgramSerialization.compactSourceDataBits a hash mask) =
    ((algorithms hN g p source hcorrect imageOT).machineSourceLaw a0 ha a hash mask).map
      (encodeOutput hN g) := by
  rw [compile, QuantumOracleBackend.flatCompile_law]
  exact circuit_law hN g p source hcorrect imageOT a0 ha a hash mask

end NuSeal.EncodedOriginalRecoverySource

#print axioms NuSeal.EncodedOriginalRecoverySource.SourcePrimitive

#print axioms NuSeal.EncodedOriginalRecoverySource.typedSourceIO

#print axioms NuSeal.EncodedOriginalRecoverySource.sourceSignature

#print axioms NuSeal.EncodedOriginalRecoverySource.rebuildSignature

#print axioms NuSeal.EncodedOriginalRecoverySource.signature

#print axioms NuSeal.EncodedOriginalRecoverySource.circuit

#print axioms NuSeal.EncodedOriginalRecoverySource.implementation

#print axioms NuSeal.EncodedOriginalRecoverySource.algorithms

#print axioms NuSeal.EncodedOriginalRecoverySource.encodeOutput

#print axioms NuSeal.EncodedOriginalRecoverySource.circuit_law

#print axioms NuSeal.EncodedOriginalRecoverySource.compile

#print axioms NuSeal.EncodedOriginalRecoverySource.compile_law
