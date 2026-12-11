import Theoretical.Recovery.EncodedClassicalOriginalRecoveryComplete
import Theoretical.Transfer.Classical.EncodedClassicalOriginalProgramsResources
import Theoretical.Recovery.EncodedOriginalRecoveryResourcesComplete

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Measured resources for the actual classical complete recovery program.
Only unchanged DAG syntax envelopes and actual classical primitive prices are
used. The resulting budget charges every complete tape and physical machine. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedClassicalOriginalRecoveryResources
open EncodedOracleDAG WrapperResources ClassicalOracleBackend
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalPrimitives
open EncodedOriginalQuantumPrograms hiding Programs
open EncodedOriginalRecoveryResources

/-- Every oracle output wire is charged to its actual classical implementation. -/
theorem source_wires_le {sig : Signature} (impl : Implementation sig)
    {n w : Nat} (p : Program sig n w) :
    w ≤ n+p.constants+p.gates+p.oracleCost (fun op => (impl op).measuredResource) := by
  have hc : p.oracleWires ≤ p.oracleCost (fun op => (impl op).measuredResource) := by
    rw [EncodedKEEncryption.oracleWires_eq_cost]
    apply EncodedClassicalOriginalBackendBudget.oracleCost_le
    intro op
    unfold ClassicalOracleBackend.Primitive.measuredResource ClassicalOracleBackend.measuredResource
    omega
  have hw := p.wire_count
  omega

/-- Only real primitive costs are summed; the source graph and input remain runtime data. -/
def primitiveBudgetAt
    {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (isolationWidth sourceResource : Nat) : Nat :=
  (fairBits isolationWidth).measuredResource+sourceResource+
    (fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)).measuredResource+
    (receiverFirst p.outer).measuredResource+p.primitiveBudget

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (a0 : ℚ) (ha : 0<a0)
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (source : ClassicalOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

/-- The primitive envelope contains only actual supplied programs and the three
explicit kinds of fair tape used before original extraction. -/
def trialPrimitiveBudget : Nat :=
  primitiveBudgetAt p
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
    source.measuredResource

theorem trial_implementation_le (op :
    (EncodedOriginalRecoveryTrials.signature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) hN g).Op) :
    (EncodedClassicalOriginalRecoveryComplete.implementation hN g p source op).measuredResource ≤
      trialPrimitiveBudget hN g p source := by
  rcases op with (op | op)
  · simp only [EncodedClassicalOriginalRecoveryComplete.implementation,
      sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
    omega
  · rcases op with (op | op)
    · simp only [EncodedClassicalOriginalRecoveryComplete.implementation,
        EncodedClassicalOriginalRecoveryComplete.sourceImplementation,
        sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
      omega
    · rcases op with (op | op)
      · cases op <;> simp only [EncodedClassicalOriginalRecoveryComplete.implementation,
          EncodedClassicalOriginalRecoveryComplete.sourceImplementation, EncodedClassicalOriginalPrograms.Programs.sourceImplementation,
          sumImplementation, trialPrimitiveBudget, primitiveBudgetAt] <;> omega
      · have h := p.implementation_le_primitiveBudget op
        simp only [EncodedClassicalOriginalRecoveryComplete.implementation,
          EncodedClassicalOriginalRecoveryComplete.sourceImplementation,
          sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
        omega

/-- Pointwise measured bound for the exact complete program, including the
returned presence flag, all code literals and every private workspace. -/
theorem complete_measuredResource_le (R : Nat) :
    let I := EncodedOriginalRecoveryTrials.matrixWidth N
    let O := SourcePaddingCircuit.originalLength N hN+1
    let S := R*trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha+
      EncodedOriginalRecoveryOutput.checkedGateBound hN g R
    let P := S*trialPrimitiveBudget hN g p source
    (EncodedClassicalOriginalRecoveryComplete.compile hN g p source imageOT a0 ha R).measuredResource ≤
      EncodedClassicalOriginalBackendBudget.compileBudget (I+O+(I+S+P)+S+P) := by
  dsimp only
  let C := EncodedOriginalRecoveryComplete.circuit (keyWidth := keyWidth)
    (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
    hN g imageOT a0 ha R
  let S := R*trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha+
    EncodedOriginalRecoveryOutput.checkedGateBound hN g R
  let P := S*trialPrimitiveBudget hN g p source
  have hs : QuantumOracleBackend.flatSteps C.program ≤ S := by
    obtain ⟨hc,hg,hq⟩ := complete_resources (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha R
    obtain ⟨bc,bg,bq⟩ := bundle_resources (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha R
    have hcheck := EncodedOriginalRecoveryOutput.checkedCircuit_gates_le hN g keyWidth R
    have hsteps := congrArg (R*·) (trial_flatSteps (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha)
    simp only [QuantumOracleBackend.flatSteps,Nat.mul_add] at hsteps
    dsimp only [S]
    change C.program.constants+C.program.gates+C.program.calls ≤ _
    simp only [C,hc,hg,hq,bc,bg,bq]
    omega
  have hcall : C.program.calls ≤ S := by
    unfold QuantumOracleBackend.flatSteps at hs
    omega
  have hp : C.program.oracleCost (fun op =>
      (EncodedClassicalOriginalRecoveryComplete.implementation hN g p source op).measuredResource) ≤ P :=
    (EncodedExtractionController.Resources.program_cost_le_calls C.program _ _
      (trial_implementation_le hN g p source)).trans (Nat.mul_le_mul_right _ hcall)
  have hw := source_wires_le
    (EncodedClassicalOriginalRecoveryComplete.implementation hN g p source) C.program
  unfold EncodedClassicalOriginalRecoveryComplete.compile
  apply EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
  change _ ≤ EncodedOriginalRecoveryTrials.matrixWidth N+
    (SourcePaddingCircuit.originalLength N hN+1)+
    (EncodedOriginalRecoveryTrials.matrixWidth N+S+P)+S+P
  unfold QuantumOracleBackend.flatSteps at hs
  dsimp only [C] at hs hp hw
  unfold QuantumOracleBackend.flatSteps
  simp only [ClassicalOracleBackend.Primitive.measuredResource] at *
  omega
end NuSeal.EncodedClassicalOriginalRecoveryResources

#print axioms NuSeal.EncodedClassicalOriginalRecoveryResources.source_wires_le
#print axioms NuSeal.EncodedClassicalOriginalRecoveryResources.primitiveBudgetAt
#print axioms NuSeal.EncodedClassicalOriginalRecoveryResources.trialPrimitiveBudget
#print axioms NuSeal.EncodedClassicalOriginalRecoveryResources.trial_implementation_le
#print axioms NuSeal.EncodedClassicalOriginalRecoveryResources.complete_measuredResource_le
