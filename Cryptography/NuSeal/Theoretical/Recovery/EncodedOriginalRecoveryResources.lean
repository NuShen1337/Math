import Theoretical.Recovery.EncodedOriginalRecoveryTrials
import Theoretical.Recovery.EncodedOriginalRecoveryResourcesSyntax
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact physical resources for the full source-recovery trial and its actual
independent static unrolling. Every sampler, source assembler and source-iO
site is charged, in addition to original public generation and extraction. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
open EncodedOriginalQuantumPrograms
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (a0 : ℚ) (ha : 0<a0)

/-- Exact constants, NAND gates and primitive sites of one full trial. -/
theorem trial_resources :
    let C := EncodedOriginalRecoveryTrials.circuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha
    let B := EncodedOriginalRecoveryWitness.rebuildCircuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
      g N imageOT a0 (N+2) ha (by omega)
    C.program.constants = 2+B.program.constants ∧
      C.program.gates = sourceGates hN+B.program.gates ∧
      C.program.calls = 2+B.program.calls := by
  dsimp only
  simp [EncodedOriginalRecoveryTrials.circuit, EncodedOriginalRecoverySource.circuit,
    Circuit.keepInput, Circuit.ofNand, sourceGates, NandArithmetic.Circuit.gates] ; omega

/-- Every repeated trial executes its own actual full syntax. -/
theorem bundle_resources (R : Nat) :
    let C := EncodedOriginalRecoveryTrials.circuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha
    let B := EncodedOriginalRecoveryTrials.bundleCircuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha R
    B.program.constants = R*C.program.constants ∧ B.program.gates = R*C.program.gates ∧
      B.program.calls = R*C.program.calls := by
  simp [EncodedOriginalRecoveryTrials.bundleCircuit]

variable (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))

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
    (EncodedOriginalRecoveryTrials.implementation hN g p source op).measuredResource ≤
      trialPrimitiveBudget hN g p source := by
  rcases op with (op | op)
  · simp only [EncodedOriginalRecoveryTrials.implementation,
      QuantumOracleBackend.sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
    omega
  · rcases op with (op | op)
    · simp only [EncodedOriginalRecoveryTrials.implementation,
        EncodedOriginalRecoverySource.implementation,
        QuantumOracleBackend.sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
      omega
    · rcases op with (op | op)
      · cases op <;> simp only [EncodedOriginalRecoveryTrials.implementation,
          EncodedOriginalRecoverySource.implementation, Programs.sourceImplementation,
          QuantumOracleBackend.sumImplementation, trialPrimitiveBudget, primitiveBudgetAt] <;> omega
      · have h := p.implementation_le_primitiveBudget op
        simp only [EncodedOriginalRecoveryTrials.implementation,
          EncodedOriginalRecoverySource.implementation,
          QuantumOracleBackend.sumImplementation, trialPrimitiveBudget, primitiveBudgetAt]
        omega

/-- A concrete scalar, containing no semantic kernels or assumed wrapper cost. -/
def trialSyntaxBudget : Nat :=
  syntaxBudgetAt (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 ha (sourceGates hN)

theorem trial_flatSteps :
    QuantumOracleBackend.flatSteps
      (EncodedOriginalRecoveryTrials.circuit (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
        hN g imageOT a0 ha).program = trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha := by
  obtain ⟨hc,hg,hq⟩ := trial_resources (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha
  simp only [QuantumOracleBackend.flatSteps, hc,hg,hq,trialSyntaxBudget,syntaxBudgetAt]

/-- The complete R-fold raw-matrix-input program has a fixed polynomial in its
explicit source dimensions and actual primitive prices, including literals. -/
theorem bundle_flat_measuredResource_le (R : Nat) :
    let C := EncodedOriginalRecoveryTrials.bundleCircuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
      hN g imageOT a0 ha R
    let I := EncodedOriginalRecoveryTrials.matrixWidth N
    let O := R*EncodedOriginalRecoveryTrials.outputWidth (keyWidth := keyWidth) hN g
    let S := R*trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha
    let P := S*trialPrimitiveBudget hN g p source
    (QuantumOracleBackend.flatCompile
      (EncodedOriginalRecoveryTrials.implementation hN g p source) C).measuredResource ≤
      QuantumOracleBackend.flatCompileBudget (I+O+(I+S+P)+S+P) := by
  dsimp only
  let C := EncodedOriginalRecoveryTrials.bundleCircuit (keyWidth := keyWidth)
    (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
    hN g imageOT a0 ha R
  let S := R*trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha
  let P := S*trialPrimitiveBudget hN g p source
  have hs : QuantumOracleBackend.flatSteps C.program = S := by
    obtain ⟨hc,hg,hq⟩ := bundle_resources (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha R
    simp only [C, QuantumOracleBackend.flatSteps, hc,hg,hq, ← Nat.mul_add]
    exact congrArg (R*·) (trial_flatSteps (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha)
  have hcall : C.program.calls ≤ S := by
    rw [← hs, QuantumOracleBackend.flatSteps]
    omega
  have hp : C.program.oracleCost (fun op =>
      (EncodedOriginalRecoveryTrials.implementation hN g p source op).measuredResource) ≤ P :=
    (EncodedExtractionController.Resources.program_cost_le_calls C.program _ _
      (trial_implementation_le hN g p source)).trans
        (Nat.mul_le_mul_right _ hcall)
  have hw := QuantumOracleBackend.source_wires_le
    (EncodedOriginalRecoveryTrials.implementation hN g p source) C.program
  apply QuantumOracleBackend.flatCompile_measuredResource_le_of_sum_le
  change _ ≤ EncodedOriginalRecoveryTrials.matrixWidth N+
    R*EncodedOriginalRecoveryTrials.outputWidth (keyWidth := keyWidth) hN g+
    (EncodedOriginalRecoveryTrials.matrixWidth N+S+P)+S+P
  have hg : C.program.constants+C.program.gates ≤ S := by
    rw [← hs, QuantumOracleBackend.flatSteps]
    omega
  dsimp only [C] at hs hp hw hg
  omega

end NuSeal.EncodedOriginalRecoveryResources

#print axioms NuSeal.EncodedOriginalRecoveryResources.trial_resources
#print axioms NuSeal.EncodedOriginalRecoveryResources.bundle_resources
#print axioms NuSeal.EncodedOriginalRecoveryResources.trialPrimitiveBudget
#print axioms NuSeal.EncodedOriginalRecoveryResources.trial_implementation_le
#print axioms NuSeal.EncodedOriginalRecoveryResources.trialSyntaxBudget
#print axioms NuSeal.EncodedOriginalRecoveryResources.trial_flatSteps
#print axioms NuSeal.EncodedOriginalRecoveryResources.bundle_flat_measuredResource_le
