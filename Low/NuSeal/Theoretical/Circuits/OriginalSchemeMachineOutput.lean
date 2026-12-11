import Theoretical.Transfer.OriginalAlgorithms
import Theoretical.Circuits.FiniteMainMachineOutput

/-! # Original scheme recovery with machine-observed deterministic stages

The actual original finite M metadata and repeated noisy payloads are unchanged.
Public count/verification and final extraction are observations of verified
ordinary-input Boolean TM2 traces. Every descriptor uses one common extractor.
The original cryptographic conditions, full-test admission and finite losses
remain explicit; this is not an unconditional whole-wrapper QPT certificate.
-/
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
namespace NuSeal.OriginalSchemeMachineOutput
open FiniteRealLaw

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

open OriginalAlgorithms FiniteMain.Algorithms

noncomputable local instance originalExtraFintype : Fintype (OriginalAlgorithms.Extra N hN g) := inferInstance

variable {Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype Desc] [Fintype OuterRT] [Nonempty OuterRT] [Fintype OuterST] [Nonempty OuterST]
  [Fintype OuterK] [Fintype Response] [Fintype ImageST] [Nonempty ImageST]
  [Fintype ImageResponse] [Fintype Code] {r k fg : Nat}

/-- Named specialization to original M finite metadata and repeated noisy
payloads. Its complete explicit type retains every primitive and admission
premise, while the algorithm record is no longer arbitrary. -/
theorem original_scheme_machine_returns_checked_answer
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (gcIO : ConcreteKEExtraction.GCExecutable g N (payloadLength N hN g) r k fg → FiniteRealLaw Code)
    (prepare : ConcretePublicModel.Public g N (Extra N hN g) OuterK → FiniteRealLaw Desc)
    (decode : ConcretePublicModel.Public g N (Extra N hN g) OuterK → Desc →
      OrientedSampler.Ciphertext (payloadLength N hN g)
        (ConcreteKEExtraction.Cipher g N (payloadLength N hN g) r Code Response) → FiniteRealLaw Bool) :
    let A := OriginalAlgorithms.build N hN g sourceIO outer imageOT gcIO prepare decode
    ∀
    (allowedOuterSender : Test Response → Prop)
    (allowedOuterReceiver : Test OuterK → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedImageReceiver : Fin (ConcreteKEExtraction.arity g N (OriginalAlgorithms.payloadLength N hN g)) →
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
    (hEndpointAdmission : ConcreteKEExtraction.Admission g N (OriginalAlgorithms.payloadLength N hN g)
      A.outer A.imageOT A.gcIO A.payload A.decode allowedOuterSender allowedImageReceiver allowedGCIO)
    (a0 epsilon0 : ℚ) (ha : 0 < a0) (hepsilon : 0 < epsilon0)
    (hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N),
      allowedOuterReceiver ((A.recipe.receiverExperiment A.outer.first).challengeTest j (A.machinePublicTest a0 ha)))
    (hSourceAdmission : allowedSourceIO (A.machineSourceTest a0 ha))
    (hEndpointSmall : KE.endpointLoss (CompiledPublicData.length g N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa g N (OriginalAlgorithms.payloadLength N hN g)) (CompiledPublicData.length g N))
      r rhoOuterSender rhoImageReceiver deltaGCIO ≤ (orientedThreshold a0 (OriginalAlgorithms.payloadLength N hN g) : ℝ)/16)
    (hLossSmall : (CompiledPublicData.length g N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob (PublicExtraction.Good A.experiment a0))
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN sourceInstance w = true),
    2/3 < (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
      (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (A.machineSourceLaw a0 ha sourceInstance hash))).iid
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).prob
      (fun trials => (FinalSourceMatrixTM2.returnedOriginal hN g sourceInstance trials).isSome = true) := by
  dsimp only
  exact FiniteMain.Algorithms.original_source_machine_returns_checked_answer
    (OriginalAlgorithms.build N hN g sourceIO outer imageOT gcIO prepare decode)

end NuSeal.OriginalSchemeMachineOutput
