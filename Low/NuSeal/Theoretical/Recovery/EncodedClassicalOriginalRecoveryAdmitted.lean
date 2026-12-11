import Theoretical.Recovery.EncodedOriginalRecoveryMain
import Theoretical.Transfer.Classical.EncodedClassicalOriginalAdmissions

/-! The four actual bounded-program admissions are discharged before the
finite main theorem is applied. Honest source and garbling obfuscators remain
classical programs; H and fresh decoding are actual classical code.
One resource monomial is chosen before N and before every test or context. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalRecoveryAdmitted
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedClassicalOriginalAdmissions EncodedClassicalOriginalAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalPrimitiveAdmissions (ReceiverInstance)
open FiniteMain.Algorithms

attribute [local irreducible] SourcePaddingCircuit.code UniversalNand.Code.serialize
  SourceProgramSerialization.compactSourceGenerator EncodedOriginalRecoveryComplete.compile

/-- The two admissions whose input widths follow the transported graph. -/
private def publicAdmissions
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial) (Ca da : Nat) : Prop :=
  ConcreteKEExtraction.Admission data.graph N (payloadWidth data.graph N)
    (data.programs.outer.toOT data.correct) imageOT
    (fun C => data.programs.gcIO.law (GarblingCircuit.description C))
    (InnerMatrixScheme.Generated.repeatedPayload data.graph N (OriginalAlgorithms.repeatCount N))
    (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) data.graph N data.programs.rawDecode)
    (AllowedTest bound N responseWidth) (fun _ => AllowedTest bound N k)
    (AllowedTest bound N codeWidth) ∧
  AllowedTest bound N s (originalSourceTest data.programs imageOT data.correct Ca da)

/-- Only equality transport is used; no program, field, or law is replaced. -/
private theorem publicAdmissions_toOriginal
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN)
    {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial) (Ca da : Nat)
    (h : publicAdmissions data imageOT bound Ca da) :
    publicAdmissions (data.toOriginal hN ha hc) imageOT bound Ca da := by
  subst a
  subst capacity
  exact h

section Original
variable {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (hN : 16≤N)
  (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
    (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
  {ImageST ImageResponse : Type*}
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial)
  (Ca da : Nat) (hCa : 0<Ca)

private theorem source_machine_admitted
    (h : publicAdmissions data imageOT bound Ca da) :
    AllowedTest bound N s
      ((EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct imageOT).machineSourceTest (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)) := by
  rw [FiniteMain.Algorithms.machineSourceTest_eq]
  have hs := h.2
  simp only [originalSourceTest, OriginalAlgorithms.payloadLength,
    EncodedOriginalRecoverySource.algorithms, OriginalAlgorithms.build,
    FiniteMain.Algorithms.rebuild, FiniteMain.Algorithms.publicData,
    FiniteMain.Algorithms.experiment, FiniteMain.Algorithms.probes,
    EncodedOriginalPublicT.experiment, EncodedOriginalPublicT.probes] at hs ⊢
  exact hs

private theorem receiver_machine_admitted
    (h : EncodedClassicalOriginalReceiver.originalAdmission hN data imageOT bound Ca da) :
    let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct imageOT
    ∀ j : Fin (CompiledPublicData.length data.graph N),
      AllowedTest bound N keyWidth ((A.recipe.receiverExperiment A.outer.first).challengeTest j
        (A.machinePublicTest (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa))) := by
  dsimp only
  intro j
  rw [FiniteMain.Algorithms.machinePublicTest_eq]
  have hs := h j
  simp only [OriginalAlgorithms.payloadLength,
    EncodedOriginalRecoverySource.algorithms, OriginalAlgorithms.build,
    FiniteMain.Algorithms.recipe,
    FiniteMain.Algorithms.publicData, FiniteMain.Algorithms.publicTest,
    FiniteMain.Algorithms.experiment, FiniteMain.Algorithms.probes,
    EncodedOriginalPublicT.experiment, EncodedOriginalPublicT.probes,
    EncodedReceiverChallengeOriginalRawContext.obfuscate] at hs ⊢
  exact hs

end Original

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
  (Ca da : Nat) (hCa : 0<Ca)

/-- Package the original graph and actual programs together across the exact
original length/capacity equalities. Both honest obfuscators are classical. -/
def originalData (N : Nat) (hN : 16≤N) :=
  (ReceiverInstance.mk (g N) (p N).toQuantum (QuantumOracleBackend.fromClassical (sourceIO N))
    (hcorrect N)).toOriginal hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

include hCa in
/-- Pointwise recovery with the exact common budget of the actual tests. -/
theorem actual_at_index (bound : Monomial) (N : ℕ) (hN : 16 ≤ N)
    (admitted : Admissions (g N) (image N) (himage N) (p N) (sourceIO N) (hcorrect N) bound Ca da) :
    let data := originalData g image p sourceIO hcorrect N hN
    let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct
      ((image N).toCircuitOT (himage N))
    ∀
    (rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO : ℝ)
    (hOuterSender : A.outer.SenderKernelBound (AllowedTest bound N (responseWidth N)) rhoOuterSender)
    (hOuterReceiver : KernelComparison (AllowedTest bound N (keyWidth N)) rhoOuterReceiver
      ((uniform (Bits (outerRT N))).map (A.outer.first false))
      ((uniform (Bits (outerRT N))).map (A.outer.first true)))
    (hImageSender : A.imageOT.toOT.SenderBound
      (fun test => AllowedTest bound N (imageResponse N) (fun response => pure (test response))) rhoImageSender)
    (hImageSmall : rhoImageSender < 1)
    (hImageReceiver : ∀ j : Fin (ConcreteKEExtraction.arity data.graph N
      (OriginalAlgorithms.payloadLength N hN data.graph)),
      KernelComparison (AllowedTest bound N (k N)) rhoImageReceiver
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first false))
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first true)))
    (hGCIO : GarblingCircuit.NandIOBound A.gcIO (AllowedTest bound N (codeWidth N)) deltaGCIO)
    (hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO (AllowedTest bound N (s N)) deltaSourceIO)
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute data.graph))
    (epsilon0 : ℚ) (hepsilon : 0<epsilon0)
    (hEndpointSmall : KE.endpointLoss (CompiledPublicData.length data.graph N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa data.graph N
        (OriginalAlgorithms.payloadLength N hN data.graph)) (CompiledPublicData.length data.graph N))
      (r N) rhoOuterSender rhoImageReceiver deltaGCIO ≤
        (orientedThreshold (inverseThreshold Ca da N)
          (OriginalAlgorithms.payloadLength N hN data.graph) : ℝ)/16)
    (hLossSmall : (CompiledPublicData.length data.graph N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob
      (PublicExtraction.Good A.experiment (inverseThreshold Ca da N)))
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true),
    2/3 < ((EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true)  := by
  dsimp only
  intro rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO
    hOuterSender hOuterReceiver hImageSender hImageSmall hImageReceiver hGCIO hSourceIO hSourceCorrect
    epsilon0 hepsilon hEndpointSmall hLossSmall hMass a hyes
  let data := originalData g image p sourceIO hcorrect N hN
  have hp : publicAdmissions data ((image N).toCircuitOT (himage N)) bound Ca da :=
    publicAdmissions_toOriginal
      (ReceiverInstance.mk (g N) (p N).toQuantum (QuantumOracleBackend.fromClassical (sourceIO N))
        (hcorrect N)) hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
      ((image N).toCircuitOT (himage N)) bound Ca da ⟨admitted.endpoint, admitted.source⟩
  have hrecv := receiver_machine_admitted hN data ((image N).toCircuitOT (himage N)) bound Ca da hCa
    (admitted.receiver hN)
  have hsrc := source_machine_admitted hN data ((image N).toCircuitOT (himage N)) bound Ca da hCa hp
  exact EncodedOriginalRecoveryMain.actual_program_returns_checked_answer hN data.graph data.programs
    data.source data.correct ((image N).toCircuitOT (himage N))
    (AllowedTest bound N (responseWidth N)) (AllowedTest bound N (keyWidth N))
    (fun test => AllowedTest bound N (imageResponse N) (fun response => pure (test response)))
    (fun _ => AllowedTest bound N (k N)) (AllowedTest bound N (codeWidth N)) (AllowedTest bound N (s N))
    rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO
    hOuterSender hOuterReceiver hImageSender hImageSmall admitted.imageDecoder hImageReceiver
    hGCIO hSourceIO hSourceCorrect hp.1 (inverseThreshold Ca da N) epsilon0
    (inverseThreshold_pos Ca da N hCa) hepsilon hrecv hsrc hEndpointSmall hLossSmall hMass a hyes


include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa in
/-- Actual original finite recovery with every wrapper admission discharged.
Only genuine primitive security/correctness, good mass, small losses and a YES
instance remain after component polynomial resources choose the common bound. -/
theorem actual_program_returns_checked_answer :
    ∃ bound : Monomial, ∀ N (hN : 16≤N),
    let data := originalData g image p sourceIO hcorrect N hN
    let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct
      ((image N).toCircuitOT (himage N))
    ∀
    (rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO : ℝ)
    (hOuterSender : A.outer.SenderKernelBound (AllowedTest bound N (responseWidth N)) rhoOuterSender)
    (hOuterReceiver : KernelComparison (AllowedTest bound N (keyWidth N)) rhoOuterReceiver
      ((uniform (Bits (outerRT N))).map (A.outer.first false))
      ((uniform (Bits (outerRT N))).map (A.outer.first true)))
    (hImageSender : A.imageOT.toOT.SenderBound
      (fun test => AllowedTest bound N (imageResponse N) (fun response => pure (test response))) rhoImageSender)
    (hImageSmall : rhoImageSender < 1)
    (hImageReceiver : ∀ j : Fin (ConcreteKEExtraction.arity data.graph N
      (OriginalAlgorithms.payloadLength N hN data.graph)),
      KernelComparison (AllowedTest bound N (k N)) rhoImageReceiver
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first false))
        ((uniform (Fin (r N) → Bool)).map (A.imageOT.toOT.first true)))
    (hGCIO : GarblingCircuit.NandIOBound A.gcIO (AllowedTest bound N (codeWidth N)) deltaGCIO)
    (hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO (AllowedTest bound N (s N)) deltaSourceIO)
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute data.graph))
    (epsilon0 : ℚ) (hepsilon : 0<epsilon0)
    (hEndpointSmall : KE.endpointLoss (CompiledPublicData.length data.graph N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa data.graph N
        (OriginalAlgorithms.payloadLength N hN data.graph)) (CompiledPublicData.length data.graph N))
      (r N) rhoOuterSender rhoImageReceiver deltaGCIO ≤
        (orientedThreshold (inverseThreshold Ca da N)
          (OriginalAlgorithms.payloadLength N hN data.graph) : ℝ)/16)
    (hLossSmall : (CompiledPublicData.length data.graph N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob
      (PublicExtraction.Good A.experiment (inverseThreshold Ca da N)))
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true),
    2/3 < ((EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  obtain ⟨bound, hbound⟩ := all_classical_admissions_family g image himage p sourceIO hcorrect
    hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
    himageResponse hdecoder Ca da hCa
  exact ⟨bound, fun N hN => actual_at_index g image himage p sourceIO hcorrect Ca da hCa bound N hN (hbound N)⟩

end Family
end NuSeal.EncodedClassicalOriginalRecoveryAdmitted

#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.publicAdmissions
#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.publicAdmissions_toOriginal
#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.source_machine_admitted
#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.receiver_machine_admitted
#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.originalData
#print axioms NuSeal.EncodedClassicalOriginalRecoveryAdmitted.actual_program_returns_checked_answer
