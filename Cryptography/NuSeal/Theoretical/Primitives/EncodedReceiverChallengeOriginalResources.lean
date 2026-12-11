import Theoretical.Primitives.EncodedReceiverChallengeOriginalTest
import Theoretical.Primitives.EncodedReceiverChallengeOriginalContextResources
import Theoretical.Primitives.EncodedReceiverChallengeTrace

set_option backward.isDefEq.respectTransparency false

/-! Concrete resource formulas for the original receiver reduction, including
point serialization, public generation, raw Fwd and the complete original T. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallengeOriginalTest
open EncodedOracleDAG

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (j : Fin (CompiledPublicData.length g N))
  (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)

@[simp] theorem circuit_constants :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).program.constants =
      (3+2*CompiledPublicData.length g N)+
        (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
          (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).program.constants := by
  simp only [circuit,EncodedReceiverChallenge.circuit_constants,
    EncodedReceiverChallengeOriginalContext.circuit_constants,publicT,Circuit.constants_relabel]

@[simp] theorem circuit_calls :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).program.calls =
      (3+CompiledPublicData.length g N)+
        (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
          (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).program.calls := by
  simp only [circuit,EncodedReceiverChallenge.circuit_calls,
    EncodedReceiverChallengeOriginalContext.circuit_calls,publicT,Circuit.calls_relabel]

/-- Every classical computation in honest context generation is included. -/
theorem circuit_gates :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).program.gates =
      ((SourceProgramSerialization.pointGenerator (SourcePaddingCircuit.originalLength N hN)
        (SourcePaddingCircuit.originalCapacity N hN)
        ⟨0,SourceProgramSerialization.originalLength_pos N hN⟩).gates+
      ((EncodedOriginalPublicGeneration.sourceIOCircuit g N).gates+
        (CompilerFwdCircuit.witnessCircuit g N).gates)+8*keyWidth)+
      (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).program.gates := by
  simp only [circuit,EncodedReceiverChallenge.circuit_gates,
    EncodedReceiverChallengeOriginalContext.circuit_gates,publicT,Circuit.gates_relabel]

/-- The independently established polynomial context envelope bounds exactly
these gates; the final T remains the same concrete original public controller. -/
theorem circuit_gates_le :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).program.gates ≤
      (EncodedReceiverChallengeOriginalContext.classicalGateEnvelope g N+8*keyWidth)+
      (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).program.gates := by
  simp only [circuit,EncodedReceiverChallenge.circuit_gates,publicT,Circuit.gates_relabel]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (EncodedReceiverChallengeOriginalContext.circuit_gates_le_envelope N hN g) _) _

end NuSeal.EncodedReceiverChallengeOriginalTest
