import Theoretical.Recovery.FiniteMainMachineRecovery
import Theoretical.Circuits.FinalSourceMatrixTM2Output

/-! # Conditional source recovery with a genuinely returned stopped-machine answer

All deterministic count/test/extract/mask/final-check/first-selection stages
are linked to actual Boolean machine traces. Source matrix entries themselves
are ordinary raw bit inputs; no precompiled source-check descriptor is needed.
H/query kernels retain their explicit primitive/admission conditions.
Whole-wrapper QPT is not inferred.
-/
namespace NuSeal.FiniteMain
open FiniteRealLaw
variable {N : Nat} {hN : 16 ≤ N} {s m : Nat}
  {g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m}
  {payloadLength r k fg : Nat}
  {Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype Extra] [Fintype Desc] [Fintype OuterRT] [Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST] [Fintype OuterK] [Fintype Response]
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] [Fintype Code]
namespace Algorithms
variable (A : Algorithms N hN g payloadLength r k fg Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code)


theorem original_source_machine_returns_checked_answer
    (allowedOuterSender : Test Response → Prop)
    (allowedOuterReceiver : Test OuterK → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedImageReceiver : Fin (ConcreteKEExtraction.arity g N payloadLength) →
      Test (Fin k → Bool) → Prop)
    (allowedGCIO : Test Code → Prop)
    (allowedSourceIO : Test (CompiledPublicData.Code s) → Prop)
    (rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver deltaGCIO deltaSourceIO : ℝ)
    (hOuterSender : A.outer.SenderKernelBound allowedOuterSender rhoOuterSender)
    (hOuterReceiver : KernelComparison allowedOuterReceiver rhoOuterReceiver
      ((uniform OuterRT).map (A.outer.first false)) ((uniform OuterRT).map (A.outer.first true)))
    (hImageSender : A.imageOT.toOT.SenderBound allowedImageSender rhoImageSender)
    (hImageSmall : rhoImageSender < 1)
    (hImageDecoder : ∀ choice receiver, allowedImageSender (A.imageOT.toOT.decode choice receiver))
    (hImageReceiver : ∀ j, KernelComparison (allowedImageReceiver j) rhoImageReceiver
      ((uniform (Fin r → Bool)).map (A.imageOT.toOT.first false))
      ((uniform (Fin r → Bool)).map (A.imageOT.toOT.first true)))
    (hGCIO : GarblingCircuit.NandIOBound A.gcIO allowedGCIO deltaGCIO)
    (hSourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size A.sourceIO allowedSourceIO deltaSourceIO)
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      A.sourceIO (CompiledSourceRecovery.execute g))
    (hEndpointAdmission : ConcreteKEExtraction.Admission g N payloadLength
      A.outer A.imageOT A.gcIO A.payload A.decode allowedOuterSender allowedImageReceiver allowedGCIO)
    (a0 epsilon0 : ℚ) (ha : 0 < a0) (hepsilon : 0 < epsilon0)
    (hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N),
      allowedOuterReceiver ((A.recipe.receiverExperiment A.outer.first).challengeTest j (A.machinePublicTest a0 ha)))
    (hSourceAdmission : allowedSourceIO (A.machineSourceTest a0 ha))
    (hEndpointSmall : KE.endpointLoss (CompiledPublicData.length g N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa g N payloadLength) (CompiledPublicData.length g N))
      r rhoOuterSender rhoImageReceiver deltaGCIO ≤ (orientedThreshold a0 payloadLength : ℝ)/16)
    (hLossSmall : (CompiledPublicData.length g N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob (PublicExtraction.Good A.experiment a0))
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN sourceInstance w = true) :
    2/3 < (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
      (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (A.machineSourceLaw a0 ha sourceInstance hash))).iid
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).prob
      (fun trials => (FinalSourceMatrixTM2.returnedOriginal hN g sourceInstance trials).isSome = true) := by
  let law := (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
    (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
      (A.machineSourceLaw a0 ha sourceInstance hash))).iid
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0))
  have hprob := FinalSourceMatrixTM2.returnedOriginal_probability hN g law sourceInstance
  change 2/3 < law.prob (fun trials =>
    (FinalSourceMatrixTM2.returnedOriginal hN g sourceInstance trials).isSome = true)
  apply lt_of_lt_of_eq ?_ hprob.symm
  have h := A.original_source_recovery_with_machine_postprocessing
      allowedOuterSender allowedOuterReceiver allowedImageSender allowedImageReceiver allowedGCIO
      allowedSourceIO rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver
      deltaGCIO deltaSourceIO hOuterSender hOuterReceiver hImageSender
      hImageSmall hImageDecoder hImageReceiver hGCIO hSourceIO
      hSourceCorrect hEndpointAdmission a0 epsilon0 ha hepsilon hReceiverAdmission
      hSourceAdmission hEndpointSmall hLossSmall hMass sourceInstance
      hyes
  simp only [verifyAnswer, decodeTrial, ← CompiledExtractionMachine.publicExtract_eq] at h ⊢
  exact h


end Algorithms
end NuSeal.FiniteMain
