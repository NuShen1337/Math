import Theoretical.Recovery.EncodedOriginalRecoveryEventual
import Theoretical.Recovery.EncodedOriginalRecoveryEventualResources

/-! Polynomial resources and eventual success are proved for the same actual
program on the same transported original graph. Both resource monomials are
chosen before the six negligible gaps; the success cutoff stays unspecified. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryEventualCombined
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalPrimitiveAdmissions EncodedKEHybridAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalRecoveryAdmitted FiniteMain.Algorithms

section Family
variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (himage : ∀ N, (image N).Correct)
  (p : ∀ N, EncodedOriginalClassicalCrypto.Programs (g N) N (r N) (k N)
    (image N).firstCircuit.gates (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hcorrect : ∀ N, (p N).outer.Correct)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded (fun N => (image N).firstCircuit.gates))
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)



include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa hCe in
/-- One complete actual program is both polynomially bounded and eventually
successful under the original primitive security and good-mass assumptions. -/
theorem actual_program_polynomial_and_eventually_successful :
    ∃ bound programBound : Monomial,
    ∀ (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : Nat → ℝ),
    Negligible outerSender → Negligible outerReceiver → Negligible imageSender →
    Negligible imageReceiver → Negligible gcGap → Negligible sourceGap →
    ∃ N0, ∃ h0 : 16≤N0, ∀ N (hN0 : N0≤N),
    let hN : 16≤N := h0.trans hN0
    let data := originalData g image p sourceIO hcorrect N hN
    let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct
      ((image N).toCircuitOT (himage N))
    ∀
    (hOuterSender : A.outer.SenderKernelBound (AllowedTest bound N (responseWidth N)) (outerSender N))
    (hOuterReceiver : KernelComparison (AllowedTest bound N (keyWidth N)) (outerReceiver N)
      ((uniform (Bits (outerRT N))).map (A.outer.first false))
      ((uniform (Bits (outerRT N))).map (A.outer.first true)))
    (hImageSender : A.imageOT.toOT.SenderBound
      (fun test => AllowedTest bound N (imageResponse N) (fun response => pure (test response))) (imageSender N))
    (hImageReceiver : ∀ j : Fin (ConcreteKEExtraction.arity data.graph N
      (OriginalAlgorithms.payloadLength N hN data.graph)),
      KernelComparison (AllowedTest bound N (k N)) (imageReceiver N)
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first false))
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first true)))
    (hGCIO : GarblingCircuit.NandIOBound A.gcIO (AllowedTest bound N (codeWidth N)) (gcGap N))
    (hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO (AllowedTest bound N (s N)) (sourceGap N))
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute data.graph))
    (hMass : ((inverseThreshold Ce de N) : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob
      (PublicExtraction.Good A.experiment (inverseThreshold Ca da N)))
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true),
    let program := EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))
    program.measuredResource ≤ programBound.eval N ∧
      2/3 < (program.law (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  obtain ⟨bound, hsuccess⟩ :=
    EncodedOriginalRecoveryEventual.actual_program_eventually_returns_checked_answer
      g image himage p sourceIO hcorrect hm hr hk hfg houterRT houterST hkey hcode hresponse hd
      hfirst hsender hsourceIO hgcIO hH hfresh himageResponse hdecoder Ca da Ce de hCa hCe
  obtain ⟨programBound, hresource⟩ :=
    EncodedOriginalRecoveryEventualResources.original_complete_polynomial_envelope
      g image himage p sourceIO hcorrect Ca da Ce de hCa hCe hm hr hk hfg houterRT houterST
      hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  refine ⟨bound, programBound, fun outerSender outerReceiver imageSender imageReceiver gcGap sourceGap
    hOS hOR hIS hIR hGC hSrc => ?_⟩
  obtain ⟨N0,h0,hmain⟩ := hsuccess outerSender outerReceiver imageSender imageReceiver gcGap sourceGap
    hOS hOR hIS hIR hGC hSrc
  refine ⟨N0,h0,fun N hN0 => ?_⟩
  dsimp only
  intro hOuterSender hOuterReceiver hImageSender hImageReceiver hGCIO hSourceIO hSourceCorrect hMass a hyes
  constructor
  · exact hresource N (h0.trans hN0)
  · exact hmain N hN0 hOuterSender hOuterReceiver hImageSender hImageReceiver hGCIO hSourceIO
      hSourceCorrect hMass a hyes

end Family
end NuSeal.EncodedOriginalRecoveryEventualCombined

#print axioms NuSeal.EncodedOriginalRecoveryEventualCombined.actual_program_polynomial_and_eventually_successful
