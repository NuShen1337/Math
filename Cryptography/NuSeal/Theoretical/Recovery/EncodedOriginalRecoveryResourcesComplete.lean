import Theoretical.Recovery.EncodedOriginalRecoveryResourcesFamily
import Theoretical.Recovery.EncodedOriginalRecoveryComplete
import Theoretical.Circuits.FinalSourceMatrixCircuitFamily

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Resource closure for the actual emitted original answer: independent full
trials followed by extraction, mask removal, raw-matrix checking and the actual
first-checked NAND selector, compiled to one finite quantum gate list. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
open EncodedOriginalQuantumPrograms SourceProgramSerialization
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

@[simp] theorem compiledInputLength_cast {s a b m : Nat} (h : a=b)
    (g : Compiler.EvaluatorGraph s a m) (N : Nat) :
    CompilerSignedPayload.compiledInputLength (castGraph h g) N =
      CompilerSignedPayload.compiledInputLength g N := by cases h; rfl

section Pointwise
variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (a0 : ℚ) (ha : 0<a0)
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))

/-- Final deterministic checking adds its actual NAND gates and no primitive call. -/
theorem complete_resources (R : Nat) :
    let B := EncodedOriginalRecoveryTrials.bundleCircuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
      hN g imageOT a0 ha R
    let C := EncodedOriginalRecoveryComplete.circuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
      hN g imageOT a0 ha R
    C.program.constants = B.program.constants ∧
      C.program.gates = B.program.gates+(EncodedOriginalRecoveryOutput.checkedCircuit hN g keyWidth R).gates ∧
      C.program.calls = B.program.calls := by
  simp [EncodedOriginalRecoveryComplete.circuit,Circuit.keepInput,Circuit.ofNand,
    NandArithmetic.Circuit.gates]
  exact NandArithmetic.Circuit.gates_relabel _ _

/-- Pointwise measured bound for the exact complete program, including the
returned presence flag, all code literals and every private workspace. -/
theorem complete_flat_measuredResource_le (R : Nat) :
    let I := EncodedOriginalRecoveryTrials.matrixWidth N
    let O := SourcePaddingCircuit.originalLength N hN+1
    let S := R*trialSyntaxBudget (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) hN g imageOT a0 ha+
      EncodedOriginalRecoveryOutput.checkedGateBound hN g R
    let P := S*trialPrimitiveBudget hN g p source
    (EncodedOriginalRecoveryComplete.compile hN g p source imageOT a0 ha R).measuredResource ≤
      QuantumOracleBackend.flatCompileBudget (I+O+(I+S+P)+S+P) := by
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
      (EncodedOriginalRecoveryTrials.implementation hN g p source op).measuredResource) ≤ P :=
    (EncodedExtractionController.Resources.program_cost_le_calls C.program _ _
      (trial_implementation_le hN g p source)).trans (Nat.mul_le_mul_right _ hcall)
  have hw := QuantumOracleBackend.source_wires_le
    (EncodedOriginalRecoveryTrials.implementation hN g p source) C.program
  unfold EncodedOriginalRecoveryComplete.compile
  apply QuantumOracleBackend.flatCompile_measuredResource_le_of_sum_le
  change _ ≤ EncodedOriginalRecoveryTrials.matrixWidth N+
    (SourcePaddingCircuit.originalLength N hN+1)+
    (EncodedOriginalRecoveryTrials.matrixWidth N+S+P)+S+P
  unfold QuantumOracleBackend.flatSteps at hs
  dsimp only [C] at hs hp hw
  unfold QuantumOracleBackend.flatSteps
  omega
end Pointwise

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (familySourceLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive (familySourceDescriptor N) (s N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (hsource : QuantumOracleBackend.PolynomialFamily source)

include hm in
theorem familyCheckedGates_polynomiallyBounded (R : Nat → Nat) (hR : PolynomiallyBounded R) :
    PolynomiallyBounded (fun N => 3+FinalSourceMatrixTM2.batchGateBound
      (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)) := by
  have hL := CompilerSignedPayload.compiledInputLength_polynomiallyBounded g hm
  have hcheck := FinalSourceMatrixCircuit.gateBound_polynomiallyBounded
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded
  have hg : PolynomiallyBounded (fun N => FinalSourceMatrixTM2.gateBound
      (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N)) :=
    polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 500)
        (polynomiallyBounded_pow (polynomiallyBounded_add hL (polynomiallyBounded_const 1)) 5))
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) familySourceLength_polynomiallyBounded))
      (polynomiallyBounded_const 3)) hcheck
  exact polynomiallyBounded_add (polynomiallyBounded_const 3)
    (polynomiallyBounded_add (polynomiallyBounded_mul hR
      (polynomiallyBounded_add hg (polynomiallyBounded_mul (polynomiallyBounded_const 8)
        (polynomiallyBounded_add familySourceLength_polynomiallyBounded
          (polynomiallyBounded_const 1))))) (polynomiallyBounded_const 3))

include hCe hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh hsource in
/-- Complete polynomial admission for the actual returned-answer program. The
only code resource hypotheses concern supplied source iO, image iO, H, fresh
decoding and honest OT circuits; the entire recovery wrapper is constructed. -/
theorem original_complete_polynomial_envelope :
    ∃ bound : Monomial, ∀ N (hN : 16≤N),
      let g0 := castGraph (familySourceLength_eq N hN) (g N)
      let p0 := castPrograms (familySourceLength_eq N hN) (p N)
      let src := castPrimitiveInput (familySourceDescriptor_eq N hN) (source N)
      let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold Ce de N)
      (EncodedOriginalRecoveryComplete.compile hN g0 p0 src (imageOT N)
        (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa) R).measuredResource ≤
          bound.eval N := by
  let R := fun N => FiniteMain.Algorithms.repetitionCount (familySourceLength N)
    (inverseThreshold Ce de N)
  let G := fun N => 3+FinalSourceMatrixTM2.batchGateBound
    (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)
  let S := fun N => R N*syntaxBudgetAt (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold Ca da N)
    (inverseThreshold_pos Ca da N hCa) (familySourceGates N)+G N
  let P := fun N => S N*primitiveBudgetAt (p N)
    (EncodedOriginalRecoveryIsolation.tapeWidth (familySourceLength N)) (source N).measuredResource
  let I := fun N : Nat => N^2*N^2
  let O := fun N => familySourceLength N+1
  have hrpt : PolynomiallyBounded R := repetitionCount_polynomiallyBounded
    familySourceLength Ce de hCe familySourceLength_polynomiallyBounded
  have hG : PolynomiallyBounded G := familyCheckedGates_polynomiallyBounded g hm R hrpt
  have hS : PolynomiallyBounded S := polynomiallyBounded_add (polynomiallyBounded_mul hrpt
    (familyTrialSyntax_polynomiallyBounded g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd)) hG
  have hP : PolynomiallyBounded P := polynomiallyBounded_mul hS
    (familyTrialPrimitive_polynomiallyBounded g p source hm hr houterRT houterST hkey hresponse
      hfirst hsender hgcIO hH hfresh hsource)
  have hI : PolynomiallyBounded I :=
    polynomiallyBounded_mul sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
  have hO : PolynomiallyBounded O :=
    polynomiallyBounded_add familySourceLength_polynomiallyBounded (polynomiallyBounded_const 1)
  have hA := polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hI hO)
      (polynomiallyBounded_add (polynomiallyBounded_add hI hS) hP)) hS) hP
  obtain ⟨bound,hbound⟩ := QuantumOracleBackend.flatCompileBudget_comp_polynomiallyBounded hA
  refine ⟨bound,fun N hN => ?_⟩
  dsimp only
  apply (complete_flat_measuredResource_le hN
    (castGraph (familySourceLength_eq N hN) (g N)) (imageOT N)
    (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (castPrograms (familySourceLength_eq N hN) (p N))
    (castPrimitiveInput (familySourceDescriptor_eq N hN) (source N)) _).trans
  have hrad : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    simp [sourceFamilyRadius,hN]
  simpa only [I,O,S,P,R,G,trialSyntaxBudget,trialPrimitiveBudget,
    EncodedOriginalRecoveryTrials.matrixWidth, EncodedOriginalRecoveryOutput.checkedGateBound,
    syntaxBudgetAt_cast,primitiveBudgetAt_cast,compiledInputLength_cast,
    castPrimitiveInput_measuredResource,familySourceGates_eq N hN,
    familySourceLength_eq N hN,hrad] using hbound N

end Family
end NuSeal.EncodedOriginalRecoveryResources

#print axioms NuSeal.EncodedOriginalRecoveryResources.compiledInputLength_cast
#print axioms NuSeal.EncodedOriginalRecoveryResources.complete_resources
#print axioms NuSeal.EncodedOriginalRecoveryResources.complete_flat_measuredResource_le
#print axioms NuSeal.EncodedOriginalRecoveryResources.familyCheckedGates_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.original_complete_polynomial_envelope
