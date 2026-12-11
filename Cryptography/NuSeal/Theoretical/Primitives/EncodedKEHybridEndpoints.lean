import Theoretical.Primitives.EncodedKEHybridGC
import Theoretical.Primitives.EncodedKEHybridSender

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Complete sender and gcIO challenge DAGs ending at an actual supplied
common-oracle graph. The semantic certificate identifies only that final graph;
all surrounding challenge wrappers are constructed here. -/
namespace NuSeal.EncodedKEHybrid
open EncodedOracleDAG FiniteRealLaw EncodedKEEncryption

def ioTestCircuit {Lw known r keyWidth codeWidth responseWidth : Nat} (τ : Signature)
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (labels : Garbling.Labels (Lw+known) (Bits r))
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1) :
    Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ) codeWidth 1 :=
  ((ioCipherCircuit freshWidth descriptorWidth keys selector labels).inl τ).comp final

theorem ioTestCircuit_exact {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {τ : Signature} {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth)) (backend : Semantics τ)
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (labels : Garbling.Labels (Lw+known) (Bits r))
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1)
    (test : Test (KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)))
    (hfinal : ∀ ct, (final.eval (sumSemantics (primitiveSemantics outer gcIO) backend)
      (encodeCiphertext ct)).map (fun bits => bits 0) = test ct) (code : Bits codeWidth) :
    ((ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).eval
      (sumSemantics (primitiveSemantics outer gcIO) backend) code).map (fun bits => bits 0) =
      Garbling.codeTest labels (KE.garblingTest outer keys selector test) code := by
  rw [ioTestCircuit,Circuit.eval_comp,Circuit.eval_inl,leftSemantics_sum,ioCipherCircuit_exact]
  apply eq_of_expect_eq
  intro observe
  simp only [expect_map,expect_bind,Garbling.codeTest,KE.garblingTest]
  apply expect_congr
  intro ct
  simpa only [expect_map] using congrArg (fun law => law.expect observe) (hfinal ct)

def senderTestCircuit {Lw known r keyWidth codeWidth responseWidth : Nat} (τ : Signature)
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth)
    (pub : KE.Public known r (Bits codeWidth)) (payload : KE.Calls Lw r → Bool → Bool)
    (j : KE.Calls Lw r)
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1) :
    Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ) responseWidth 1 :=
  ((senderCipherCircuit freshWidth descriptorWidth keys pub payload j).inl τ).comp final

theorem senderTestCircuit_exact {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {τ : Signature} {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth)) (backend : Semantics τ)
    (keys : Fin Lw → Bits keyWidth) (pub : KE.Public known r (Bits codeWidth))
    (payload : KE.Calls Lw r → Bool → Bool) (j : KE.Calls Lw r)
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1)
    (test : Test (KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)))
    (hfinal : ∀ ct, (final.eval (sumSemantics (primitiveSemantics outer gcIO) backend)
      (encodeCiphertext ct)).map (fun bits => bits 0) = test ct) (challenge : Bits responseWidth) :
    ((senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).eval
      (sumSemantics (primitiveSemantics outer gcIO) backend) challenge).map (fun bits => bits 0) =
      ProductHybrid.challengeTest (uniform ST)
        (fun i => outer.send (keys (KE.callCoordinates i).1) (payload i)) j
        (fun responses => test (pub,responses)) challenge := by
  rw [senderTestCircuit,Circuit.eval_comp,Circuit.eval_inl,leftSemantics_sum,senderCipherCircuit_exact]
  apply eq_of_expect_eq
  intro observe
  simp only [expect_map,expect_bind,ProductHybrid.challengeTest]
  apply expect_congr
  intro tapes
  have hv : ProductHybrid.vector (fun i => outer.send (keys (KE.callCoordinates i).1) (payload i)) tapes =
      (fun i => outer.send (keys (KE.callCoordinates i).1) (payload i) (tapes i)) := rfl
  rw [hv]
  simpa only [expect_map] using congrArg (fun law => law.expect observe)
    (hfinal (pub,Function.update (fun i => outer.send (keys (KE.callCoordinates i).1) (payload i) (tapes i)) j challenge))

def senderHybridPayload {Lw known r codeWidth : Nat} (selector : Bits Lw)
    (context : Garbling.Output (Lw+known) (Bits r) (Bits codeWidth))
    (j i : KE.Calls Lw r) (slot : Bool) : Bool :=
  if i.val < j.val then
    if slot = selector (KE.callCoordinates i).1 then KE.labelPayload context i slot else false
  else KE.labelPayload context i slot

def senderEndpointCircuit {Lw known r keyWidth codeWidth responseWidth : Nat} (τ : Signature)
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (x : Bits known)
    (context : Garbling.Output (Lw+known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r)
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1) :=
  senderTestCircuit τ freshWidth descriptorWidth keys (KE.publicPart x context)
    (senderHybridPayload selector context j) j final

/-- The exact sender field of KE.EndpointAdmissible, for every fixed context
and challenge position, uses the same already fixed selector. -/
theorem senderEndpointCircuit_exact
    {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {τ : Signature} {RT ST ImageK Source Out : Type*}
    [Fintype ST] [Nonempty ST] [Fintype ImageK]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth)) (backend : Semantics τ)
    (first : Bool → Bits r → ImageK)
    (obfuscate : Garbling.Program (Lw+known) (Bits r) ImageK Source Out → FiniteRealLaw (Bits codeWidth))
    (source : Source) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) (x : Bits known)
    (context : Garbling.Output (Lw+known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r)
    (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1)
    (test : Test (KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)))
    (hfinal : ∀ ct, (final.eval (sumSemantics (primitiveSemantics outer gcIO) backend)
      (encodeCiphertext ct)).map (fun bits => bits 0) = test ct) (challenge : Bits responseWidth) :
    ((senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).eval
      (sumSemantics (primitiveSemantics outer gcIO) backend) challenge).map (fun bits => bits 0) =
      (KE.encryptionExperiment outer first obfuscate source keys x).zeroChallengeTest
        selector context j test challenge := by
  have hencode : (KE.encryptionExperiment outer first obfuscate source keys x).zeroEncode
      selector j.val context = fun i => outer.send (keys (KE.callCoordinates i).1)
        (senderHybridPayload selector context j i) := by
    funext i
    change outer.send (keys (KE.callCoordinates i).1)
      ((KE.encryptionExperiment outer first obfuscate source keys x).zeroHybridPayload selector j.val context i) = _
    apply congrArg (outer.send (keys (KE.callCoordinates i).1))
    funext slot
    by_cases hi : i.val < j.val <;>
      simp [SenderHybrids.Experiment.zeroHybridPayload,
        SenderHybrids.Experiment.zeroPayload,KE.encryptionExperiment,senderHybridPayload,hi]
  rw [senderEndpointCircuit,SenderHybrids.Experiment.zeroChallengeTest,hencode]
  exact senderTestCircuit_exact outer gcIO backend keys (KE.publicPart x context)
    (senderHybridPayload selector context j) j final test hfinal challenge

end NuSeal.EncodedKEHybrid
