import Theoretical.Recovery.EncodedClassicalOriginalRecoveryAdmitted
import Theoretical.Transfer.AsymptoticBudgets
import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalResources

/-! Negligible primitive losses satisfy all three original finite thresholds
beyond an unspecified finite cutoff. Every admission and public-size bound is
derived, and the conclusion concerns exactly the same compiled recovery code.
This theorem does not assert security at any specified finite parameter. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalRecoveryEventual
open EncodedOracleDAG FiniteRealLaw WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalAdmissions EncodedClassicalOriginalAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalPrimitiveAdmissions (ReceiverInstance)
open EncodedClassicalOriginalRecoveryAdmitted FiniteMain.Algorithms

theorem sizes_toOriginal
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN) :
    CompiledPublicData.length (data.toOriginal hN ha hc).graph N = CompiledPublicData.length data.graph N ∧
    EncodedCommonOracle.Original.Resources.knownLength (data.toOriginal hN ha hc).graph N =
      EncodedCommonOracle.Original.Resources.knownLength data.graph N ∧
    EncodedCommonOracle.Original.Resources.payloadLength (data.toOriginal hN ha hc).graph N =
      EncodedCommonOracle.Original.Resources.payloadLength data.graph N := by
  subst a
  subst capacity
  exact ⟨rfl,rfl,rfl⟩

section Family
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
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded (fun N => (image N).firstCircuit.gates))
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)


include hm hr hCa hCe in
/-- Eventual loss arithmetic for an arbitrary, already costed, finite resource envelope. -/
theorem eventual_at_admitted (bound : ℕ → Monomial)
    (admitted : ∀ N, Admissions (g N) (image N) (himage N) (p N) (sourceIO N) (hcorrect N) (bound N) Ca da) :
    ∀ (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : Nat → ℝ),
    Negligible outerSender → Negligible outerReceiver → Negligible imageSender →
    Negligible imageReceiver → Negligible gcGap → Negligible sourceGap →
    ∃ N0, ∃ h0 : 16≤N0, ∀ N (hN0 : N0≤N),
    let hN : 16≤N := h0.trans hN0
    let data := originalData g image p sourceIO hcorrect N hN
    let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct
      ((image N).toCircuitOT (himage N))
    ∀
    (hOuterSender : A.outer.SenderKernelBound (AllowedTest (bound N) N (responseWidth N)) (outerSender N))
    (hOuterReceiver : KernelComparison (AllowedTest (bound N) N (keyWidth N)) (outerReceiver N)
      ((uniform (Bits (outerRT N))).map (A.outer.first false))
      ((uniform (Bits (outerRT N))).map (A.outer.first true)))
    (hImageSender : A.imageOT.toOT.SenderBound
      (fun test => AllowedTest (bound N) N (imageResponse N) (fun response => pure (test response))) (imageSender N))
    (hImageReceiver : ∀ j : Fin (ConcreteKEExtraction.arity data.graph N
      (OriginalAlgorithms.payloadLength N hN data.graph)),
      KernelComparison (AllowedTest (bound N) N (k N)) (imageReceiver N)
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first false))
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first true)))
    (hGCIO : GarblingCircuit.NandIOBound A.gcIO (AllowedTest (bound N) N (codeWidth N)) (gcGap N))
    (hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO (AllowedTest (bound N) N (s N)) (sourceGap N))
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute data.graph))
    (hMass : ((inverseThreshold Ce de N) : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob
      (PublicExtraction.Good A.experiment (inverseThreshold Ca da N)))
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true),
    2/3 < ((EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  intro outerSender outerReceiver imageSender imageReceiver gcGap sourceGap hOS hOR hIS hIR hGC hSrc
  have hlw : PolynomiallyBounded (fun N => CompiledPublicData.length (g N) N) :=
    generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hknown := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded
    s SourceProgramSerialization.sourceFamilyLength m g hm
  have hpayload := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded
    s SourceProgramSerialization.sourceFamilyLength m g hm
  obtain ⟨cutoff, hbudgets⟩ := AsymptoticBudgets.eventual_original_budgets
    (fun N => CompiledPublicData.length (g N) N)
    (fun N => EncodedCommonOracle.Original.Resources.knownLength (g N) N) r
    (fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N)
    hlw hknown hr hpayload outerSender outerReceiver imageSender imageReceiver gcGap sourceGap
    hOS hOR hIS hIR hGC hSrc Ca da Ce de hCa hCe
  refine ⟨max 16 cutoff, le_max_left _ _, fun N hN0 => ?_⟩
  dsimp only
  intro hOuterSender hOuterReceiver hImageSender hImageReceiver hGCIO hSourceIO hSourceCorrect hMass a hyes
  let hN : 16≤N := (le_max_left 16 cutoff).trans hN0
  let data := originalData g image p sourceIO hcorrect N hN
  obtain ⟨hL,hK,hP⟩ := sizes_toOriginal
    (ReceiverInstance.mk (g N) (p N).toQuantum (QuantumOracleBackend.fromClassical (sourceIO N))
      (hcorrect N)) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
  change CompiledPublicData.length data.graph N = CompiledPublicData.length (g N) N at hL
  change EncodedCommonOracle.Original.Resources.knownLength data.graph N =
    EncodedCommonOracle.Original.Resources.knownLength (g N) N at hK
  change EncodedCommonOracle.Original.Resources.payloadLength data.graph N =
    EncodedCommonOracle.Original.Resources.payloadLength (g N) N at hP
  have hb := hbudgets N ((le_max_right 16 cutoff).trans hN0)
  have hEndpointSmall : KE.endpointLoss (CompiledPublicData.length data.graph N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa data.graph N
        (OriginalAlgorithms.payloadLength N hN data.graph)) (CompiledPublicData.length data.graph N))
      (r N) (outerSender N) (imageReceiver N) (gcGap N) ≤
        (orientedThreshold (inverseThreshold Ca da N)
          (OriginalAlgorithms.payloadLength N hN data.graph) : ℝ)/16 := by
    change KE.endpointLoss (CompiledPublicData.length data.graph N)
      (EncodedCommonOracle.Original.Resources.knownLength data.graph N) (r N)
      (outerSender N) (imageReceiver N) (gcGap N) ≤
        (orientedThreshold (inverseThreshold Ca da N)
          (EncodedCommonOracle.Original.Resources.payloadLength data.graph N) : ℝ)/16
    simpa only [hL,hK,hP] using hb.2.1
  have hLossSmall : (CompiledPublicData.length data.graph N : ℝ)*(outerReceiver N) + sourceGap N ≤
      (inverseThreshold Ce de N : ℝ)/4 := by
    simpa only [hL] using hb.2.2
  exact actual_at_index g image himage p sourceIO hcorrect Ca da hCa (bound N) N hN (admitted N)
    (outerSender N) (outerReceiver N) (imageSender N) (imageReceiver N)
    (gcGap N) (sourceGap N) hOuterSender hOuterReceiver hImageSender hb.1 hImageReceiver
    hGCIO hSourceIO hSourceCorrect (inverseThreshold Ce de N) (inverseThreshold_pos Ce de N hCe)
    hEndpointSmall hLossSmall hMass a hyes


include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa hCe in
/-- The common admission bound precedes all negligible envelopes. A cutoff then
makes every original loss condition automatic, with no claimed finite value. -/
theorem actual_program_eventually_returns_checked_answer :
    ∃ bound : Monomial,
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
    2/3 < ((EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  obtain ⟨bound,admitted⟩ := all_classical_admissions_family g image himage p sourceIO hcorrect
    hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
    himageResponse hdecoder Ca da hCa
  exact ⟨bound, eventual_at_admitted g image himage p sourceIO hcorrect hm hr Ca da Ce de hCa hCe
    (fun _ => bound) admitted⟩

end Family
end NuSeal.EncodedClassicalOriginalRecoveryEventual

#print axioms NuSeal.EncodedClassicalOriginalRecoveryEventual.sizes_toOriginal
#print axioms NuSeal.EncodedClassicalOriginalRecoveryEventual.actual_program_eventually_returns_checked_answer
