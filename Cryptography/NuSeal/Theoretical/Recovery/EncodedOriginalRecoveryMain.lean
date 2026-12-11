import Theoretical.Recovery.EncodedOriginalRecoveryComplete
import Theoretical.Circuits.OriginalSchemeMachineOutput

/-! The existing primitive-derived original success theorem now applies to
one actual finite quantum program with an actually returned checked answer.
The algorithm has no Good oracle, conditioned sampler, semantic inverse for
source iO, or assumed wrapper implementation. Primitive security remains explicit. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryMain
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms
open FiniteMain.Algorithms

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  {ImageST ImageResponse : Type*}
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]

/-- All original branches and original cryptographic losses are retained; the
conclusion observes the actual complete program's classical output packet. -/
theorem actual_program_returns_checked_answer
    (source : EncodedOriginalRecoverySource.SourcePrimitive hN (s := s))
    (hcorrect : p.outer.Correct) (imageOT : CircuitOT r k fg ImageST ImageResponse) :
    let A := EncodedOriginalRecoverySource.algorithms hN g p source hcorrect imageOT
    ∀
    (allowedOuterSender : Test (Bits responseWidth) → Prop)
    (allowedOuterReceiver : Test (Bits keyWidth) → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedImageReceiver : Fin (ConcreteKEExtraction.arity g N (OriginalAlgorithms.payloadLength N hN g)) →
      Test (Fin k → Bool) → Prop)
    (allowedGCIO : Test (Bits codeWidth) → Prop)
    (allowedSourceIO : Test (CompiledPublicData.Code s) → Prop)
    (rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO : ℝ)
    (_hOuterSender : A.outer.SenderKernelBound allowedOuterSender rhoOuterSender)
    (_hOuterReceiver : KernelComparison allowedOuterReceiver rhoOuterReceiver
      ((uniform (Bits outerRT)).map (A.outer.first false))
      ((uniform (Bits outerRT)).map (A.outer.first true)))
    (_hImageSender : A.imageOT.toOT.SenderBound allowedImageSender rhoImageSender)
    (_hImageSmall : rhoImageSender < 1)
    (_hImageDecoder : ∀ choice receiver, allowedImageSender (A.imageOT.toOT.decode choice receiver))
    (_hImageReceiver : ∀ j, KernelComparison (allowedImageReceiver j) rhoImageReceiver
      ((uniform (Fin r → Bool)).map (A.imageOT.toOT.first false))
      ((uniform (Fin r → Bool)).map (A.imageOT.toOT.first true)))
    (_hGCIO : GarblingCircuit.NandIOBound A.gcIO allowedGCIO deltaGCIO)
    (_hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO allowedSourceIO deltaSourceIO)
    (_hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute g))
    (_hEndpointAdmission : ConcreteKEExtraction.Admission g N (OriginalAlgorithms.payloadLength N hN g)
      A.outer A.imageOT A.gcIO A.payload A.decode allowedOuterSender allowedImageReceiver allowedGCIO)
    (a0 epsilon0 : ℚ) (ha : 0<a0) (_hepsilon : 0<epsilon0)
    (_hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N),
      allowedOuterReceiver ((A.recipe.receiverExperiment A.outer.first).challengeTest j (A.machinePublicTest a0 ha)))
    (_hSourceAdmission : allowedSourceIO (A.machineSourceTest a0 ha))
    (_hEndpointSmall : KE.endpointLoss (CompiledPublicData.length g N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa g N (OriginalAlgorithms.payloadLength N hN g))
        (CompiledPublicData.length g N))
      r rhoOuterSender rhoImageReceiver deltaGCIO ≤
        (orientedThreshold a0 (OriginalAlgorithms.payloadLength N hN g) : ℝ)/16)
    (_hLossSmall : (CompiledPublicData.length g N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (_hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob (PublicExtraction.Good A.experiment a0))
    (a : SourcePaddingCircuit.originalInstance N)
    (_hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true),
    2/3 < ((EncodedOriginalRecoveryComplete.compile hN g p source imageOT a0 ha
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  dsimp only
  intro allowedOuterSender allowedOuterReceiver allowedImageSender allowedImageReceiver
    allowedGCIO allowedSourceIO rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver
    deltaGCIO deltaSourceIO hOuterSender hOuterReceiver hImageSender hImageSmall hImageDecoder
    hImageReceiver hGCIO hSourceIO hSourceCorrect hEndpointAdmission a0 epsilon0 ha hepsilon
    hReceiverAdmission hSourceAdmission hEndpointSmall hLossSmall hMass a hyes
  rw [EncodedOriginalRecoveryComplete.compile_returned_law hN g p source hcorrect imageOT
    a0 ha (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0) a
    (fun answer => answer.isSome = true)]
  exact FiniteMain.Algorithms.original_source_machine_returns_checked_answer
    (EncodedOriginalRecoverySource.algorithms hN g p source hcorrect imageOT)
    allowedOuterSender allowedOuterReceiver allowedImageSender allowedImageReceiver allowedGCIO
    allowedSourceIO rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO
    deltaSourceIO hOuterSender hOuterReceiver hImageSender hImageSmall hImageDecoder hImageReceiver
    hGCIO hSourceIO hSourceCorrect hEndpointAdmission a0 epsilon0 ha hepsilon hReceiverAdmission
    hSourceAdmission hEndpointSmall hLossSmall hMass a hyes

end NuSeal.EncodedOriginalRecoveryMain

#print axioms NuSeal.EncodedOriginalRecoveryMain.actual_program_returns_checked_answer

#print axioms NuSeal.EncodedOriginalRecoveryTrials.extraFintype
#print axioms NuSeal.EncodedOriginalRecoverySource.Bits
