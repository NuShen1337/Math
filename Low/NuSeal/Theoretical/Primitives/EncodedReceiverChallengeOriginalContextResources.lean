import Theoretical.Primitives.EncodedReceiverChallengeOriginalContext
import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationResources

/-! # Actual classical NAND resources of the original receiver context

The oracle budget is exact and separate. These bounds count the physical point
serialization, public generation, and raw Fwd computations. They do not assert
a uniform generator or a realization of the accepted source-iO primitive.
-/
noncomputable section
namespace NuSeal.EncodedReceiverChallengeOriginalContext
open EncodedOracleDAG WrapperResources NandMachineFamilyResources

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

theorem witnessInputLength_le_rawWidth : CompilerFwdCircuit.inputLength g N ≤ rawWidth g N := by
  change (s+CompiledPublicData.tapeLength g N)+SourcePaddingCircuit.originalLength N hN ≤
    (SourcePaddingCircuit.originalLength N hN+s)+
      (CompiledPublicData.tapeLength g N+
        EncodedOriginalPublicGeneration.keyTapeWidth (InnerMatrixScheme.Generated.config g N))
  omega

def gateBound : Nat :=
  (3+SourcePaddingCircuit.originalDescriptorLength N hN *
    SourceProgramSerialization.pointSelectorBound (SourcePaddingCircuit.originalLength N hN))+
  (EncodedOriginalPublicGeneration.gateBound g N+200000*(rawWidth g N+1)^6)

theorem circuit_gates_le : (circuit N hN g).program.gates ≤ gateBound N hN g := by
  rw [circuit_gates]
  apply Nat.add_le_add
  · exact SourceProgramSerialization.pointGenerator_gates_le _ _ _
  · apply Nat.add_le_add (EncodedOriginalPublicGeneration.sourceIOCircuit_gates_le g N)
    exact (CompilerFwdCircuit.witnessCircuit_gates_le_input g N).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (witnessInputLength_le_rawWidth N hN g) 1) 6))

section Family
variable (s a m : Nat → Nat) (gs : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m)

include hm in
theorem generationCircuit_gates_polynomiallyBounded :
    PolynomiallyBounded (fun N => (generationCircuit (gs N) N).gates) := by
  have ha : PolynomiallyBounded a := polynomiallyBounded_of_le hm (fun N => by
    have h := (gs N).program.wire_count
    omega)
  have hi : PolynomiallyBounded (fun N => CompilerFwdCircuit.inputLength (gs N) N) :=
    polynomiallyBounded_add
      (ConstructedPublicTestCircuit.compInput_polynomiallyBounded s a m gs hm) ha
  have hw : PolynomiallyBounded (fun N => (CompilerFwdCircuit.witnessCircuit (gs N) N).gates) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_mul (polynomiallyBounded_const 200000)
        (polynomiallyBounded_pow (polynomiallyBounded_add hi (polynomiallyBounded_const 1)) 6))
      (fun N => CompilerFwdCircuit.witnessCircuit_gates_le_input (gs N) N)
  simp only [generationCircuit_gates]
  exact polynomiallyBounded_add
    (EncodedOriginalPublicGeneration.gates_polynomiallyBounded s a m gs hm) hw

end Family

/-- A total public-N envelope avoids placing dependent source arities into a
family binder. On every original parameter it bounds the physical context. -/
def classicalGateEnvelope {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) : Nat :=
  SourceProgramSerialization.pointGateBound
    (SourceProgramSerialization.sourceFamilyLength N)
    (SourceProgramSerialization.sourceFamilyCapacity N)+
  (generationCircuit g N).gates

theorem circuit_gates_le_envelope :
    (circuit N hN g).program.gates ≤ classicalGateEnvelope g N := by
  rw [circuit_gates, classicalGateEnvelope, generationCircuit_gates]
  apply Nat.add_le_add_right
  simpa only [SourceProgramSerialization.sourceFamilyLength,
    SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN,
    SourceProgramSerialization.pointGateBound] using
      SourceProgramSerialization.pointGenerator_gates_le
        (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN)
        ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩

/-- Polynomially bounded actual evaluator wires suffice for the entire
classical context construction, independently of every sampled source code. -/
theorem classicalGateEnvelope_polynomiallyBounded (s a m : Nat → Nat)
    (gs : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun N => classicalGateEnvelope (gs N) N) := by
  have hp : PolynomiallyBounded (fun N => SourceProgramSerialization.pointGateBound
      (SourceProgramSerialization.sourceFamilyLength N)
      (SourceProgramSerialization.sourceFamilyCapacity N)) := by
    unfold SourceProgramSerialization.pointGateBound
    exact polynomiallyBounded_add (polynomiallyBounded_const 3)
      (polynomiallyBounded_mul
        (SourceProgramSerialization.point_descriptionBits_polynomiallyBounded _ _
          SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
          SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded)
        (SourceProgramSerialization.point_selectorBound_polynomiallyBounded _
          SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded))
  exact polynomiallyBounded_add hp
    (generationCircuit_gates_polynomiallyBounded s a m gs hm)

end NuSeal.EncodedReceiverChallengeOriginalContext
