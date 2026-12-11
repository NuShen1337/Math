import Theoretical.Bounds.NativeWorkTests

/-! Full cost of the checked solver, at the budget of its fresh response. -/
noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalRecoveryData
open EncodedOriginalQuantumPrograms hiding Programs
open EncodedClassicalOriginalPrimitives EncodedOriginalRecoveryResources SourceProgramSerialization
open EncodedClassicalOriginalRecoveryResources EncodedClassicalOriginalRecoveryEventualResources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
attribute [local irreducible] SourcePaddingCircuit.code UniversalNand.Code.serialize
  SourceProgramSerialization.compactSourceGenerator EncodedClassicalOriginalRecoveryComplete.compile
variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (himage : ∀ N, (image N).Correct)
  (p : ∀ N, EncodedClassicalOriginalPrograms.Programs (g N) N (r N) (k N)
    (image N).firstCircuit.gates (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hcorrect : ∀ N, (p N).outer.Correct)
  {W : ℕ → ℕ} (hW : ∀ n, n ≤ W n)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded (fun N => (image N).firstCircuit.gates))
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : Within W (fun N => (p N).adversary.measuredResource))
  (hfresh : Within W (fun N => (p N).fresh.measuredResource))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))


include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  hW in
theorem checked_cost_at (da de : ℕ) (ca ce : ℕ → ℕ) (pa : ∀ n, 0 < ca n) (pe : ∀ n, 0 < ce n)
    (costa : Within W ca) (coste : Within W ce) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      let data := EncodedClassicalOriginalRecoveryData.originalData g image p sourceIO hcorrect N hN
      let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold (ce N) de N)
      (EncodedClassicalOriginalRecoveryComplete.compile hN data.graph data.programs data.source
        ((image N).toCircuitOT (himage N)) (inverseThreshold (ca N) da N)
        (inverseThreshold_pos (ca N) da N (pa N)) R).measuredResource ≤ bound.eval (W N) := by
  let qp := p
  let qs := sourceIO
  let imageOT := fun N => (image N).toCircuitOT (himage N)
  let R := fun N => FiniteMain.Algorithms.repetitionCount (SourceProgramSerialization.sourceFamilyLength N)
    (inverseThreshold (ce N) de N)
  let G := fun N => 3 + FinalSourceMatrixTM2.batchGateBound
    (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)
  let S := fun N => R N * syntaxBudgetAt (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold (ca N) da N)
    (inverseThreshold_pos (ca N) da N (pa N)) (familySourceGates N) + G N
  let P := fun N => S N * primitiveBudgetAt (qp N)
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourceProgramSerialization.sourceFamilyLength N))
    (qs N).measuredResource
  let I := fun N : Nat => N^2*N^2
  let O := fun N => SourceProgramSerialization.sourceFamilyLength N + 1
  have hrpt : Within W R := within_repetitions hW SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded de pe coste
  have hG : Within W G := checker_budget g hW hm hrpt
  have hS : Within W S := (hrpt.mul (syntax_budget g imageOT hW hm hr hk hfg hkey hcode hresponse hd ca da pa costa)).add hG
  have ht := fairBits_polynomialFamily _ (EncodedOriginalPublicGeneration.tape_polynomiallyBounded
    s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hf := receiverFirst_polynomialFamily (fun N => (p N).outer) houterRT hkey hfirst
  have hi := fairBits_polynomialFamily _ (isolationTape_polynomiallyBounded _
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded)
  have hp := primitive_cost g image p hW hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  have hP : Within W P := hS.mul
    ((Within.of_poly hW (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add hi hsourceIO) ht) hf)).add hp)
  have hI : PolynomiallyBounded I :=
    polynomiallyBounded_mul sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
  have hO : PolynomiallyBounded O := polynomiallyBounded_add
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded (polynomiallyBounded_const 1)
  have hI' := Within.of_poly hW hI
  have hA := (((hI'.add (Within.of_poly hW hO)).add ((hI'.add hS).add hP)).add hS).add hP
  obtain ⟨bound,hbound⟩ := Within.comp EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded hA
  refine ⟨bound, fun N hN => ?_⟩
  dsimp only
  let data := EncodedClassicalOriginalRecoveryData.originalData g image p sourceIO hcorrect N hN
  have hlength : SourceProgramSerialization.sourceFamilyLength N =
      SourcePaddingCircuit.originalLength N hN := by
    simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN]
  have hcapacity : SourceProgramSerialization.sourceFamilyCapacity N =
      SourcePaddingCircuit.originalCapacity N hN := by
    simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN]
  have htransport := toOriginal_budgets
    (Instance.mk (g N) (qp N) (qs N) (hcorrect N)) hN hlength hcapacity
    (imageOT N) (inverseThreshold (ca N) da N) (inverseThreshold_pos (ca N) da N (pa N))
    (sourceGates hN) (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
  have hsyntax : syntaxBudgetAt (keyWidth := keyWidth N) (codeWidth := codeWidth N)
      (responseWidth := responseWidth N) (dWidth := dWidth N) data.graph N (imageOT N)
      (inverseThreshold (ca N) da N) (inverseThreshold_pos (ca N) da N (pa N)) (sourceGates hN) =
      syntaxBudgetAt (keyWidth := keyWidth N) (codeWidth := codeWidth N)
        (responseWidth := responseWidth N) (dWidth := dWidth N) (g N) N (imageOT N)
        (inverseThreshold (ca N) da N) (inverseThreshold_pos (ca N) da N (pa N)) (sourceGates hN) := htransport.1
  have hprimitive : primitiveBudgetAt data.programs
      (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
      data.source.measuredResource = primitiveBudgetAt (qp N)
        (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
        (qs N).measuredResource := htransport.2.1
  have hinput : CompilerSignedPayload.compiledInputLength data.graph N =
      CompilerSignedPayload.compiledInputLength (g N) N := htransport.2.2
  have hrad : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    simp [sourceFamilyRadius, hN]
  apply (complete_measuredResource_le hN data.graph (imageOT N)
    (inverseThreshold (ca N) da N) (inverseThreshold_pos (ca N) da N (pa N)) data.programs data.source _).trans
  dsimp only [trialSyntaxBudget, EncodedClassicalOriginalRecoveryResources.trialPrimitiveBudget,
    EncodedOriginalRecoveryOutput.checkedGateBound, EncodedOriginalRecoveryTrials.matrixWidth]
  rw [hsyntax, hprimitive, hinput]
  simpa only [I, O, S, P, R, G, familySourceGates_eq N hN, hlength, hrad] using hbound N

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  hW in
theorem checked_cost (Ca da Ce de : ℕ) (hCa : 0 < Ca) (hCe : 0 < Ce) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      let data := EncodedClassicalOriginalRecoveryData.originalData g image p sourceIO hcorrect N hN
      let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold Ce de N)
      (EncodedClassicalOriginalRecoveryComplete.compile hN data.graph data.programs data.source
        ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N)
        (inverseThreshold_pos Ca da N hCa) R).measuredResource ≤ bound.eval (W N) :=
  checked_cost_at g image himage p sourceIO hcorrect hW hm hr hk hfg houterRT houterST hkey hcode hresponse hd
    hfirst hsender hsourceIO hgcIO hH hfresh da de (fun _ => Ca) (fun _ => Ce) (fun _ => hCa) (fun _ => hCe)
    (Within.const Ca) (Within.const Ce)
end NuSeal.NativeWork
