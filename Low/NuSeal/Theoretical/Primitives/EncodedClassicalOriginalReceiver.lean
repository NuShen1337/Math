import Theoretical.Transfer.Classical.EncodedClassicalOriginalPrograms
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumReceiverFamily

/-! The original receiver distinguisher is lowered to actual classical
fair-tape NAND code. The raw source primitive, honest receiver-first program,
and entire public T use their genuine classical implementations. Quantum
inclusion appears only in exact law identification, never as a security premise. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalReceiver
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalPrimitives
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedOriginalPayload hiding Bits
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Pointwise
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m) (N capacity : Nat)

def contextImplementation
    (source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s) :
    ClassicalOracleBackend.Implementation (EncodedOriginalQuantumReceiverFamily.contextSignature g N capacity)
  | .uniformPoint => fairBits a
  | .sourceIO => source
  | .generationTape => fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)

theorem contextImplementation_law_eq
    (source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s) :
    ClassicalOracleBackend.semantics (contextImplementation g N capacity source) =
      QuantumOracleBackend.semantics (EncodedOriginalQuantumReceiverFamily.contextImplementation g N capacity
        (QuantumOracleBackend.fromClassical source)) := by
  funext op x
  cases op with
  | uniformPoint => exact (fairBits_law a x).trans (QuantumOracleBackend.fairBits_law a x).symm
  | sourceIO => exact (QuantumOracleBackend.fromClassical_law source x).symm
  | generationTape => exact (fairBits_law _ x).trans (QuantumOracleBackend.fairBits_law _ x).symm

def receiverImplementation
    (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth) :
    ClassicalOracleBackend.Implementation (EncodedReceiverChallenge.receiverSignature keyWidth) :=
  fun _ => outer.receiverClassical

theorem receiverImplementation_law_eq
    (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth) :
    ClassicalOracleBackend.semantics (receiverImplementation outer) =
      QuantumOracleBackend.semantics (EncodedReceiverChallenge.honestReceiverImplementation outer) := by
  funext op x
  exact (QuantumOracleBackend.fromClassical_law outer.receiverClassical x).symm

variable (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s)

def implementation := sumImplementation
  (sumImplementation (contextImplementation g N capacity source) (receiverImplementation p.outer)) p.implementation

theorem implementation_law_eq :
    ClassicalOracleBackend.semantics (implementation g N capacity p source) =
      QuantumOracleBackend.semantics (EncodedOriginalQuantumReceiverFamily.implementation g N capacity
        p.toQuantum (QuantumOracleBackend.fromClassical source)) := by
  rw [implementation, EncodedOriginalQuantumReceiverFamily.implementation,
    semantics_sumImplementation, semantics_sumImplementation,
    QuantumOracleBackend.semantics_sumImplementation, QuantumOracleBackend.semantics_sumImplementation,
    contextImplementation_law_eq, receiverImplementation_law_eq, p.implementation_law_eq]
  rfl

def compileTest (seed : Fin a) {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) : ClassicalOracleBackend.Primitive keyWidth 1 :=
  ClassicalOracleBackend.compiledPrimitive (implementation g N capacity p source)
    (EncodedOriginalQuantumReceiverFamily.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N capacity seed imageOT j a0 kappa ha hk)

set_option backward.isDefEq.respectTransparency false in
theorem compileTest_law_eq (seed : Fin a) {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (x : Bits keyWidth) :
    (compileTest g N capacity p source seed imageOT j a0 kappa ha hk).law x =
      (EncodedOriginalQuantumReceiverFamily.compileTest g N capacity seed p.toQuantum
        (QuantumOracleBackend.fromClassical source) imageOT j a0 kappa ha hk).law x := by
  rw [compileTest, ClassicalOracleBackend.compiledPrimitive_law, implementation_law_eq,
    EncodedOriginalQuantumReceiverFamily.compileTest, QuantumOracleBackend.flatCompile_law]

end Pointwise

end NuSeal.EncodedClassicalOriginalReceiver

#print axioms NuSeal.EncodedClassicalOriginalReceiver.contextImplementation
#print axioms NuSeal.EncodedClassicalOriginalReceiver.contextImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalReceiver.receiverImplementation
#print axioms NuSeal.EncodedClassicalOriginalReceiver.receiverImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalReceiver.implementation
#print axioms NuSeal.EncodedClassicalOriginalReceiver.implementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalReceiver.compileTest
#print axioms NuSeal.EncodedClassicalOriginalReceiver.compileTest_law_eq
