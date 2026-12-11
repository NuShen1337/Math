import Theoretical.Recovery.PublicExtraction
import Theoretical.Primitives.KEPrivacy

/-! # Primitive assumptions feed the actual public extraction test

This connection eliminates the KE endpoint premise from PublicExtraction.
Primitive security, actual graph refinement and complete-test resource admission
remain explicit; no separate KE security or extraction-success premise remains.
-/
namespace NuSeal.KE
open FiniteRealLaw

section
variable {Pub Desc : Type*} [fintypePub : Fintype Pub] [fintypeDesc : Fintype Desc]
  {payloadLength Lw kappa rImg : Nat}
  {OuterRT OuterST OuterK Response ImageST ImageK ImageResponse Circuit Code Raw Executable : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response]
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageK] [Fintype ImageResponse]
  [Fintype Code] [DecidableEq ImageK]

variable
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : TwoMessageOT (ImageTape rImg) ImageST ImageK ImageResponse)
    (evaluate : Circuit → (Fin (Lw + knownCount kappa Lw) → Bool) → Option Bool)
    (parse : Raw → Option (Garbling.Labels (Lw + knownCount kappa Lw) (ImageTape rImg)))
    (capacity : Nat)
    (compiler : Garbling.PaddedCompiler imageOT.first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (payload : Pub → Bool → FiniteRealLaw (OrientedSampler.Payload payloadLength))
    (keys : Pub → Fin Lw → OuterK) (statement : Pub → Fin kappa → Bool)
    (decode : Pub → Desc → OrientedSampler.Ciphertext payloadLength
      (Ciphertext Lw (knownCount kappa Lw) rImg Code Response) → FiniteRealLaw Bool)
    (circuit : Circuit)

noncomputable def publicExperiment (context : Pub × Desc) :=
  orientedExperiment (payload context.1) outer imageOT.first (obfuscate ∘ compiler.compile)
    circuit (keys context.1) (statement context.1) (decode context.1 context.2)

noncomputable def publicProbes (context : Pub × Desc) (j : Fin Lw) :=
  encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile)
    circuit (keys context.1) (queryKnownInput (statement context.1) (Sum.inr j))

omit fintypePub fintypeDesc in
/-- A single selector and simulator per fixed public key work for all H
outputs and all probes. Primitive tests include the whole actual oracle. -/
theorem public_common_endpoints_from_primitives
    [Fintype Pub] [Fintype Desc]
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (hgraph : evaluate circuit = totalKEFunction verify)
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (Lw + knownCount kappa Lw) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (houter : outer.SenderKernelBound allowedOuter rhoOuter)
    (himageSender : imageOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (ImageTape rImg)).map (imageOT.first false))
      ((uniform (ImageTape rImg)).map (imageOT.first true)))
    (hio : Garbling.IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO deltaIO)
    (hadmissible : ∀ p selector d query,
      EndpointAdmissible outer imageOT.first (obfuscate ∘ compiler.compile)
        circuit (keys p) selector (queryKnownInput (statement p) query)
        ((publicExperiment outer imageOT evaluate parse capacity compiler obfuscate
          payload keys statement decode circuit (p,d)).commonOracle (nextPowerOfTwo payloadLength))
        allowedOuter allowedReceiver allowedIO) :
    PublicExtraction.CommonEndpoints
      (publicExperiment outer imageOT evaluate parse capacity compiler obfuscate
        payload keys statement decode circuit)
      (publicProbes outer imageOT evaluate parse capacity compiler obfuscate keys statement circuit)
      (fun p => verify (statement p))
      (endpointLoss Lw (knownCount kappa Lw) rImg rhoOuter rhoReceiver deltaIO) := by
  intro p
  obtain ⟨selector, hs⟩ := exists_common_query_endpoints outer imageOT evaluate parse
    capacity compiler obfuscate allowedOuter allowedImageSender allowedReceiver allowedIO
    rhoOuter rhoImageSender rhoReceiver deltaIO houter himageSender hrhoImageSender
    hdecoder hreceiver hio (keys p) circuit verify hgraph
  refine ⟨selector, simulatorLaw outer (obfuscate ∘ compiler.compile) (keys p) selector, ?_⟩
  intro d query
  have h := hs (statement p)
    ((publicExperiment outer imageOT evaluate parse capacity compiler obfuscate
      payload keys statement decode circuit (p,d)).commonOracle (nextPowerOfTwo payloadLength))
    (hadmissible p selector d) query
  cases query <;> exact h

/-- The primitive-derived loss enters the fixed means once. It is not
multiplied by the number of extractor samples or probes. -/
theorem public_good_mass_from_primitives
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (hgraph : evaluate circuit = totalKEFunction verify)
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (Lw + knownCount kappa Lw) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (houter : outer.SenderKernelBound allowedOuter rhoOuter)
    (himageSender : imageOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (ImageTape rImg)).map (imageOT.first false))
      ((uniform (ImageTape rImg)).map (imageOT.first true)))
    (hio : Garbling.IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO deltaIO)
    (hadmissible : ∀ p selector d query,
      EndpointAdmissible outer imageOT.first (obfuscate ∘ compiler.compile)
        circuit (keys p) selector (queryKnownInput (statement p) query)
        ((publicExperiment outer imageOT evaluate parse capacity compiler obfuscate
          payload keys statement decode circuit (p,d)).commonOracle (nextPowerOfTwo payloadLength))
        allowedOuter allowedReceiver allowedIO)
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (a0 : ℚ) (samplingKappa : Nat) (ha : 0 < a0) (hk : 0 < samplingKappa)
    (hsmall : endpointLoss Lw (knownCount kappa Lw) rImg rhoOuter rhoReceiver deltaIO ≤
      (orientedThreshold a0 payloadLength : ℝ) / 16) :
    let E := publicExperiment outer imageOT evaluate parse capacity compiler obfuscate
      payload keys statement decode circuit
    let probes := publicProbes outer imageOT evaluate parse capacity compiler obfuscate keys statement circuit
    (freshContext keyLaw H).prob (PublicExtraction.Good E a0) *
        (1 - (1/2 : ℝ)^samplingKappa) ≤
      keyLaw.kernelAcceptance (PublicExtraction.test H E probes
        (fun p => verify (statement p)) a0 samplingKappa) := by
  apply PublicExtraction.public_test_good_mass _ _ _ _ _ a0 samplingKappa _ ha hk hsmall
  exact public_common_endpoints_from_primitives outer imageOT evaluate parse capacity compiler
    obfuscate payload keys statement decode circuit verify hgraph allowedOuter allowedImageSender
    allowedReceiver allowedIO rhoOuter rhoImageSender rhoReceiver deltaIO houter himageSender
    hrhoImageSender hdecoder hreceiver hio hadmissible

end
end NuSeal.KE
