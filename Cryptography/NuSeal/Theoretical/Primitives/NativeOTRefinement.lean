import Theoretical.Primitives.PrimitiveLawRefinement
import Theoretical.Primitives.Interfaces.EncodedOriginalNativeOTSecurity
import Theoretical.Primitives.EncodedClassicalOriginalNativeOTSecurity

/-! # From reference OT games to the two native roles

A reference sender has a statistical selected-slot guarantee for every first
message. Finite implementations may perturb each receiver and sender law.
The receiver loss is 2*eR and the sender loss is delta+2*eS. One slot sequence
works for both roles, all payloads and all classical or finite-gate quantum
testers. Perfect honest correctness remains checked algorithm data; it is
not inferred from statistical closeness.
-/
namespace NuSeal.NativeOTRefinement
open EncodedOracleDAG FiniteRealLaw EncodedOriginalNativeRoles PrimitiveLawRefinement

structure ReferenceLaws (native : OTFamily) where
  receiver : ∀ lam, Bool → FiniteRealLaw (Bits (native.keyWidth lam))
  sender : ∀ lam, Bits (native.keyWidth lam) → (Bool → Bool) →
    FiniteRealLaw (Bits (native.responseWidth lam))

structure Refines (native : OTFamily) (reference : ReferenceLaws native)
    (eR eS : Nat → ℝ) : Prop where
  receiver : ∀ lam choice, totalVariation (native.receiverLaw lam choice)
    (reference.receiver lam choice) ≤ eR lam
  sender : ∀ lam key payload, totalVariation ((native.ot lam).senderLaw key payload)
    (reference.sender lam key payload) ≤ eS lam

def StatisticalSender {native : OTFamily} (reference : ReferenceLaws native)
    (delta : Nat → ℝ) : Prop :=
  ∀ lam key, ∃ slot : Bool, ∀ payload payload', payload slot = payload' slot →
    totalVariation (reference.sender lam key payload)
      (reference.sender lam key payload') ≤ delta lam

def ReceiverSecureClassical {native : OTFamily} (reference : ReferenceLaws native) : Prop :=
  ∀ program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1),
    ClassicalOracleBackend.PolynomialFamily program → Negligible (fun lam =>
      (reference.receiver lam false).kernelAcceptance
        (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)) -
      (reference.receiver lam true).kernelAcceptance
        (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)))

def ReceiverSecureQuantum {native : OTFamily} (reference : ReferenceLaws native) : Prop :=
  ∀ program : QuantumOracleBackend.Family native.keyWidth (fun _ => 1),
    QuantumOracleBackend.PolynomialFamily program → Negligible (fun lam =>
      (reference.receiver lam false).kernelAcceptance
        (EncodedOriginalSecurityEnvelopes.programTest (program lam)) -
      (reference.receiver lam true).kernelAcceptance
        (EncodedOriginalSecurityEnvelopes.programTest (program lam)))

/-- Quantifiers are derived from pointwise statistical security, not assumed
in the native strong-sender form. The selected slots are proof data, not an
oracle supplied to the cryptographic reduction. -/
theorem Refines.selected_sender_gap {native : OTFamily} {reference : ReferenceLaws native}
    {eR eS delta : Nat → ℝ} (h : Refines native reference eR eS)
    (hs : StatisticalSender reference delta)
    (keys : ∀ lam, Bits (native.keyWidth lam)) :
    ∃ slots : Nat → Bool, ∀ payload payload' : Nat → Bool → Bool,
      (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
      ∀ lam (test : Test (Bits (native.responseWidth lam))),
        |((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance test -
          ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance test| ≤
          delta lam + eS lam + eS lam := by
  classical
  choose slots hslots using (fun lam => hs lam (keys lam))
  refine ⟨slots, ?_⟩
  intro payload payload' heq lam test
  have hgap := gap_refinement
    ((native.ot lam).senderLaw (keys lam) (payload lam))
    ((native.ot lam).senderLaw (keys lam) (payload' lam))
    (reference.sender lam (keys lam) (payload lam))
    (reference.sender lam (keys lam) (payload' lam)) test (eS lam) (eS lam)
    (h.sender lam _ _) (h.sender lam _ _)
  have hideal := (kernel_gap_le_tv _ _ test).trans
    (hslots lam (payload lam) (payload' lam) (heq lam))
  linarith

theorem Refines.toClassical {native : OTFamily} {reference : ReferenceLaws native}
    {eR eS delta : Nat → ℝ} (h : Refines native reference eR eS)
    (hr : ReceiverSecureClassical reference) (hs : StatisticalSender reference delta)
    (heR : Negligible eR) (heS : Negligible eS) (hd : Negligible delta)
    (outer image : Nat → Nat) :
    EncodedClassicalOriginalNativeOTSecurity.NativeSecurity native outer image := by
  constructor
  · intro program hprogram
    have hn : Negligible (fun lam =>
        (native.receiverLaw lam false).kernelAcceptance
          (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)) -
        (native.receiverLaw lam true).kernelAcceptance
          (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam))) := by
      apply negligible_refinement (hr program hprogram) heR heR
      intro lam
      exact gap_refinement _ _ _ _ _ _ _ (h.receiver lam false) (h.receiver lam true)
    exact ⟨negligible_implies_negligibleOnProtectedRoles outer hn,
      negligible_implies_negligibleOnProtectedRoles image hn⟩
  · intro keys
    obtain ⟨slots, hslots⟩ := h.selected_sender_gap hs keys
    refine ⟨slots, ?_⟩
    intro payload payload' heq program _hprogram
    have hn := negligible_of_pointwise_bound
      (negligible_add (negligible_add hd heS) heS)
      (fun lam => hslots payload payload' heq lam
        (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)))
    exact ⟨negligible_implies_negligibleOnProtectedRoles outer hn,
      negligible_implies_negligibleOnProtectedRoles image hn⟩

theorem Refines.toQuantum {native : OTFamily} {reference : ReferenceLaws native}
    {eR eS delta : Nat → ℝ} (h : Refines native reference eR eS)
    (hr : ReceiverSecureQuantum reference) (hs : StatisticalSender reference delta)
    (heR : Negligible eR) (heS : Negligible eS) (hd : Negligible delta)
    (outer image : Nat → Nat) :
    EncodedOriginalNativeOTSecurity.NativeSecurity native outer image := by
  constructor
  · intro program hprogram
    have hn : Negligible (fun lam =>
        (native.receiverLaw lam false).kernelAcceptance
          (EncodedOriginalSecurityEnvelopes.programTest (program lam)) -
        (native.receiverLaw lam true).kernelAcceptance
          (EncodedOriginalSecurityEnvelopes.programTest (program lam))) := by
      apply negligible_refinement (hr program hprogram) heR heR
      intro lam
      exact gap_refinement _ _ _ _ _ _ _ (h.receiver lam false) (h.receiver lam true)
    exact ⟨negligible_implies_negligibleOnProtectedRoles outer hn,
      negligible_implies_negligibleOnProtectedRoles image hn⟩
  · intro keys
    obtain ⟨slots, hslots⟩ := h.selected_sender_gap hs keys
    refine ⟨slots, ?_⟩
    intro payload payload' heq program _hprogram
    have hn := negligible_of_pointwise_bound
      (negligible_add (negligible_add hd heS) heS)
      (fun lam => hslots payload payload' heq lam
        (EncodedOriginalSecurityEnvelopes.programTest (program lam)))
    exact ⟨negligible_implies_negligibleOnProtectedRoles outer hn,
      negligible_implies_negligibleOnProtectedRoles image hn⟩

end NuSeal.NativeOTRefinement
