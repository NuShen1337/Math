import Theoretical.Recovery.ConcreteKEExtraction

/-! # Connected finite original-source theorem

The input record contains algorithms and genuine primitive interfaces, not
assumed KE/GC/extraction security. NAND padding, C_KE raw semantics, Comp/Ext,
public KeySim laws, count concentration and affine isolation are constructed.
Complete wrapped-test resource admission is still explicitly required.
-/
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace NuSeal.FiniteMain
open FiniteRealLaw

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  (payloadLength r k fg : Nat)
  (Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*)
  [Fintype Extra] [Fintype Desc] [Fintype OuterRT] [Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST] [Fintype OuterK] [Fintype Response]
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] [Fintype Code]

-- Keep generated no-confusion comparisons from evaluating unrelated public widths.
-- The section restores normal reducibility before the definitions and proofs below.
section
attribute [local irreducible] ConcreteKEExtraction.arity ConcreteKEExtraction.cap
  ConcreteKEExtraction.L ConcreteKEExtraction.K CompiledPublicData.length
  CompiledPublicData.tapeLength SourcePaddingCircuit.originalLength
  SourcePaddingCircuit.originalCapacity

/-- Only explicit algorithms and accepted OT primitives are stored here. -/
structure Algorithms where
  sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s)
  outer : TwoMessageOT OuterRT OuterST OuterK Response
  imageOT : CircuitOT r k fg ImageST ImageResponse
  gcIO : ConcreteKEExtraction.GCExecutable g N payloadLength r k fg → FiniteRealLaw Code
  metadata : CompiledPublicData.Code s → CompiledPublicData.Tape g N → FiniteRealLaw Extra
  payload : ConcretePublicModel.Public g N Extra OuterK → Bool →
    FiniteRealLaw (OrientedSampler.Payload payloadLength)
  prepare : ConcretePublicModel.Public g N Extra OuterK → FiniteRealLaw Desc
  decode : ConcretePublicModel.Public g N Extra OuterK → Desc →
    OrientedSampler.Ciphertext payloadLength
      (ConcreteKEExtraction.Cipher g N payloadLength r Code Response) → FiniteRealLaw Bool

end

variable {N hN g payloadLength r k fg Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code}
namespace Algorithms
variable (A : Algorithms N hN g payloadLength r k fg Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code)

noncomputable def experiment := ConcreteKEExtraction.experiment g N payloadLength
  A.outer A.imageOT A.gcIO A.payload A.decode
noncomputable def probes := ConcreteKEExtraction.probes (Extra := Extra) (Desc := Desc) g N payloadLength A.outer A.imageOT A.gcIO
noncomputable def publicData := ConcretePublicModel.publicData g N A.metadata
noncomputable def pointCode (p : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :=
  A.sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p))
noncomputable def recipe := PublicSourceReduction.recipe A.pointCode A.publicData
  (ConcretePublicModel.witness g N (Extra := Extra))
noncomputable def keyLaw := (A.recipe.receiverExperiment A.outer.first).realKeyLaw

/-- Original κ_E=N+2, with actual rational-threshold count batches. -/
noncomputable def publicTest (a0 : ℚ) :=
  PublicExtraction.test A.prepare A.experiment A.probes
    (ConcretePublicModel.verify g N (Extra := Extra) (Key := OuterK)) a0 (N+2)

noncomputable def rebuild (a0 : ℚ) :=
  PublicSourceReduction.rebuild A.publicData A.outer.first A.prepare A.experiment A.probes a0 (N+2)

noncomputable def sourceLaw (a0 : ℚ) (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hash : IsolationOutcome (SourcePaddingCircuit.originalLength N hN))
    (mask : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :=
  regenerateView (A.sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
    (.source sourceInstance hash mask))) (A.rebuild a0)

/-- Repetition ceiling is rational arithmetic, not an assumed real oracle. -/
def repetitionCount (ell : Nat) (epsilon0 : ℚ) : Nat :=
  ⌈16 * (isolationMenuLength ell : ℚ) / epsilon0⌉₊

theorem repetitionCount_bound (ell : Nat) (epsilon0 : ℚ) :
    16 * (isolationMenuLength ell : ℝ) / (epsilon0 : ℝ) ≤ repetitionCount ell epsilon0 := by
  have h := Nat.le_ceil (16 * (isolationMenuLength ell : ℚ) / epsilon0)
  unfold repetitionCount
  exact_mod_cast h

theorem original_sampling_failure (N : Nat) : (1/2 : ℝ)^(N+2) ≤ 1/4 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) (by omega : 2 ≤ N+2)
  norm_num at h ⊢
  exact h

/-- Complete finite implication from the actual primitive comparisons to an
original-radius source answer. No independent KE, GC, isolation, sampling,
Pad, raw-parser, C_KE correctness, or every-answer Ext premise appears.

`A.metadata` is the fresh public-generation kernel; choosing the original
inner-M metadata instantiates it without changing any step of this proof.
The explicit admission hypotheses remain computational-model obligations.
-/
theorem original_source_recovery_from_primitives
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
      allowedOuterReceiver ((A.recipe.receiverExperiment A.outer.first).challengeTest j (A.publicTest a0)))
    (hSourceAdmission : allowedSourceIO (sourceIOTest (A.rebuild a0)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N (Extra := Extra) (Key := OuterK)))))
    (hEndpointSmall : KE.endpointLoss (CompiledPublicData.length g N)
      (KE.knownCount (CompiledPublicStatement.fixedKappa g N payloadLength) (CompiledPublicData.length g N))
      r rhoOuterSender rhoImageReceiver deltaGCIO ≤ (orientedThreshold a0 payloadLength : ℝ)/16)
    (hLossSmall : (CompiledPublicData.length g N : ℝ)*rhoOuterReceiver + deltaSourceIO ≤ (epsilon0 : ℝ)/4)
    (hMass : (epsilon0 : ℝ) ≤ (freshContext A.keyLaw A.prepare).prob (PublicExtraction.Good A.experiment a0))
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN sourceInstance w = true) :
    2/3 < (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
      (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint
        (A.sourceLaw a0 sourceInstance hash))).iid
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).prob
      (fun trials => ∃ i,
        finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
          (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix sourceInstance)
          (SourceEncoding.decode (generatedSourceParameters N hN).radius
            (ConcretePublicModel.extract g N (trials i).2.2.1 (trials i).2.2.2.1
              (trials i).2.2.2.2.2 + (trials i).2.1)) = true) := by
  have hEndpoints := ConcreteKEExtraction.common_endpoints g N payloadLength
    A.outer A.imageOT A.gcIO A.payload A.decode allowedOuterSender allowedImageSender
    allowedImageReceiver allowedGCIO rhoOuterSender rhoImageSender rhoImageReceiver deltaGCIO
    hOuterSender hImageSender hImageSmall hImageDecoder hImageReceiver hGCIO hEndpointAdmission
  exact PublicSourceReduction.original_source_recovery N hN A.sourceIO (CompiledSourceRecovery.execute g)
    A.publicData (ConcretePublicModel.witness g N (Extra := Extra)) A.outer.first
    A.prepare A.experiment A.probes (ConcretePublicModel.verify g N) (ConcretePublicModel.extract g N)
    a0 (N+2) _ rhoOuterReceiver deltaSourceIO epsilon0
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)
    allowedOuterReceiver allowedSourceIO ha (by omega) hEndpointSmall hEndpoints hOuterReceiver
    hSourceIO hSourceCorrect (fun code data keys w hw => ConcretePublicModel.every_answer g N ((code,data),keys) w hw)
    hReceiverAdmission hSourceAdmission sourceInstance hyes (by exact_mod_cast hepsilon) hMass
    (original_sampling_failure N) hLossSmall
    (repetitionCount_bound (SourcePaddingCircuit.originalLength N hN) epsilon0)

end Algorithms
end NuSeal.FiniteMain
