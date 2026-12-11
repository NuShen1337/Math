import Theoretical.Circuits.FiniteMainMachineTest
import Theoretical.Recovery.CompiledExtractionMachine

/-!
# Original conditional recovery with actual deterministic machine postprocessing

The hypothesis list retains exactly the original primitive security, perfect
functionality, admission and finite-loss conditions. Count/relation testing and final extraction are
observed from proved ordinary-input Boolean TM2 traces. The extractor machine
is fixed before any random source descriptor, and is the same for every code. This theorem does not
turn the still-semantic H/query kernels or full wrapper into a QPT certificate.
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


theorem original_source_recovery_with_machine_postprocessing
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
      (fun trials => ∃ i,
        finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
          (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix sourceInstance)
          (SourceEncoding.decode (generatedSourceParameters N hN).radius
            (CompiledExtractionMachine.sourceExtract g N (trials i).2.2.2.1.1
              (trials i).2.2.2.2.2 + (trials i).2.1)) = true) := by
  have hReceiverAdmission' := hReceiverAdmission
  simp only [machinePublicTest_eq] at hReceiverAdmission'
  have hSourceAdmission' := hSourceAdmission
  rw [machineSourceTest_eq] at hSourceAdmission'
  have h := A.original_source_recovery_from_primitives
      allowedOuterSender allowedOuterReceiver allowedImageSender allowedImageReceiver allowedGCIO
      allowedSourceIO rhoOuterSender rhoOuterReceiver rhoImageSender rhoImageReceiver
      deltaGCIO deltaSourceIO hOuterSender hOuterReceiver hImageSender
      hImageSmall hImageDecoder hImageReceiver hGCIO hSourceIO
      hSourceCorrect hEndpointAdmission a0 epsilon0 ha hepsilon hReceiverAdmission'
      hSourceAdmission' hEndpointSmall hLossSmall hMass sourceInstance
      hyes
  simp only [machineSourceLaw_family_eq, ← CompiledExtractionMachine.publicExtract_eq] at h ⊢
  exact h

end Algorithms
end NuSeal.FiniteMain
