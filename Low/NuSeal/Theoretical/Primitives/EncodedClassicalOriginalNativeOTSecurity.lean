import Theoretical.Primitives.EncodedClassicalOriginalNativeOTRoles

/-! Security assembly for one native OT family used at both original roles.
The strong sender premise chooses one slot family before every payload pair and
test family, and that same choice works on both protected-role collections.
The original comparisons and the native support menu use these same programs.
No second OT family, caller-selected error sequence, or identity role is used. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalNativeOTSecurity
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
open EncodedClassicalOriginalSecurityEnvelopes EncodedOriginalNativeRoles
open EncodedClassicalOriginalNativeOTRoles

/-- Native OT security against actual polynomial classical fair-tape NAND program families.
The single existential slot family precedes all sender challenges and testers;
the two role conclusions refer to exactly the same resulting native gap. -/
structure NativeSecurity (native : OTFamily) (outerRole imageRole : Nat → Nat) : Prop where
  receiver : ∀ program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1),
    ClassicalOracleBackend.PolynomialFamily program →
      NegligibleOnProtectedRoles outerRole (fun lam =>
        (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
        (native.receiverLaw lam true).kernelAcceptance (programTest (program lam))) ∧
      NegligibleOnProtectedRoles imageRole (fun lam =>
        (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
        (native.receiverLaw lam true).kernelAcceptance (programTest (program lam)))
  sender : ∀ keys : ∀ lam, Bits (native.keyWidth lam), ∃ slots : Nat → Bool,
    ∀ payload payload' : Nat → Bool → Bool,
      (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
      ∀ program : ClassicalOracleBackend.Family native.responseWidth (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          NegligibleOnProtectedRoles outerRole (fun lam =>
            ((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance
                (programTest (program lam)) -
            ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance
                (programTest (program lam))) ∧
          NegligibleOnProtectedRoles imageRole (fun lam =>
            ((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance
                (programTest (program lam)) -
            ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance
                (programTest (program lam)))

namespace NativeSecurity
variable {native : OTFamily} {outerRole imageRole : Nat → Nat}

/-- Outer receiver projection retains the genuine native tester family. -/
theorem receiver_outer (security : NativeSecurity native outerRole imageRole)
    (program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1))
    (hprogram : ClassicalOracleBackend.PolynomialFamily program) :
    NegligibleOnProtectedRoles outerRole (fun lam =>
      (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
      (native.receiverLaw lam true).kernelAcceptance (programTest (program lam))) :=
  (security.receiver program hprogram).1

/-- Image receiver projection uses the same native first-message law. -/
theorem receiver_image (security : NativeSecurity native outerRole imageRole)
    (program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1))
    (hprogram : ClassicalOracleBackend.PolynomialFamily program) :
    NegligibleOnProtectedRoles imageRole (fun lam =>
      (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
      (native.receiverLaw lam true).kernelAcceptance (programTest (program lam))) :=
  (security.receiver program hprogram).2

/-- Project only the protected collection, preserving the native selected slots. -/
theorem sender_outer (security : NativeSecurity native outerRole imageRole)
    (keys : ∀ lam, Bits (native.keyWidth lam)) :
    ∃ slots : Nat → Bool, ∀ payload payload' : Nat → Bool → Bool,
      (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
      ∀ program : ClassicalOracleBackend.Family native.responseWidth (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          NegligibleOnProtectedRoles outerRole (fun lam =>
            ((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance
                (programTest (program lam)) -
            ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance
                (programTest (program lam))) := by
  obtain ⟨slots, hslots⟩ := security.sender keys
  exact ⟨slots, fun payload payload' hequal program hprogram =>
    (hslots payload payload' hequal program hprogram).1⟩

/-- The image projection is from the same slot-first native security premise. -/
theorem sender_image (security : NativeSecurity native outerRole imageRole)
    (keys : ∀ lam, Bits (native.keyWidth lam)) :
    ∃ slots : Nat → Bool, ∀ payload payload' : Nat → Bool → Bool,
      (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
      ∀ program : ClassicalOracleBackend.Family native.responseWidth (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          NegligibleOnProtectedRoles imageRole (fun lam =>
            ((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance
                (programTest (program lam)) -
            ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance
                (programTest (program lam))) := by
  obtain ⟨slots, hslots⟩ := security.sender keys
  exact ⟨slots, fun payload payload' hequal program hprogram =>
    (hslots payload payload' hequal program hprogram).2⟩

/-- Four original-index negligible gaps are derived for any admitted envelope.
Both sender conclusions and both receiver laws are the actual specializations
of this one native OT. Legal original indices retain their genuine role maps. -/
theorem originalRole_bounds (security : NativeSecurity native outerRole imageRole)
    (bound : Monomial) (roleCutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
      N ≤ outerRole N ∧ N ≤ imageRole N) :
    ∃ outerSender outerReceiver imageSender imageReceiver : Nat → ℝ,
      Negligible outerSender ∧ Negligible outerReceiver ∧
      Negligible imageSender ∧ Negligible imageReceiver ∧
      ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
        (native.ot (outerRole N)).SenderKernelBound
          (AllowedTest bound N (native.responseWidth (outerRole N))) (outerSender N) ∧
        KernelComparison (AllowedTest bound N (native.keyWidth (outerRole N)))
          (outerReceiver N) (native.receiverLaw (outerRole N) false)
          (native.receiverLaw (outerRole N) true) ∧
        (native.image (imageRole N)).toOT.SenderBound
          (fun test => AllowedTest bound N (native.responseWidth (imageRole N))
            (fun response => pure (test response))) (imageSender N) ∧
        KernelComparison (AllowedTest bound N (native.keyWidth (imageRole N)))
          (imageReceiver N) (native.receiverLaw (imageRole N) false)
          (native.receiverLaw (imageRole N) true) := by
  obtain ⟨outerSender, hos, hsouter⟩ := EncodedClassicalOriginalNativeOTRoles.sender_from_native_security native
    bound outerRole roleCutoff (fun N hN hcutoff => (hrole N hN hcutoff).1)
    security.sender_outer
  obtain ⟨outerReceiver, hor, hrouter⟩ := EncodedClassicalOriginalNativeOTRoles.receiver_from_native_security native
    bound outerRole roleCutoff (fun N hN hcutoff => (hrole N hN hcutoff).1)
    security.receiver_outer
  obtain ⟨imageSender, his, hsimage⟩ := EncodedClassicalOriginalNativeOTRoles.sender_from_native_security native
    bound imageRole roleCutoff (fun N hN hcutoff => (hrole N hN hcutoff).2)
    security.sender_image
  obtain ⟨imageReceiver, hir, hrimage⟩ := EncodedClassicalOriginalNativeOTRoles.receiver_from_native_security native
    bound imageRole roleCutoff (fun N hN hcutoff => (hrole N hN hcutoff).2)
    security.receiver_image
  exact ⟨outerSender, outerReceiver, imageSender, imageReceiver, hos, hor, his, hir,
    fun N hN hcutoff => ⟨(hsouter N hN hcutoff).1, hrouter N hN hcutoff,
      (hsimage N hN hcutoff).2, hrimage N hN hcutoff⟩⟩

/-- The support menu consumes native receiver security for the same first code. -/
theorem native_support_receiver (security : NativeSecurity native outerRole imageRole) :
    (∀ program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program →
        NegligibleOnProtectedRoles outerRole (fun lam =>
          (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
          (native.receiverLaw lam true).kernelAcceptance (programTest (program lam)))) := by
  intro program hprogram
  exact security.receiver_outer program hprogram

end NativeSecurity

/-- Native deterministic response tests admitted by actual bounded programs. -/
def allowedDet (native : OTFamily) (bound : Monomial) (lam : Nat)
    (test : Bits (native.responseWidth lam) → Bool) : Prop :=
  AllowedTest bound lam (native.responseWidth lam) (fun response => pure (test response))

namespace NativeSecurity
variable {native : OTFamily} {outerRole imageRole : Nat → Nat}

/-- One native decoder/filler envelope gives support separation on the outer
protected collection. Every honest native decoder is admitted at every index,
and the negligible sender bound is derived from the same native security. -/
theorem native_support_sender (security : NativeSecurity native outerRole imageRole) :
    ∃ bound : Monomial, ∃ rho : Nat → ℝ,
      Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      (∀ lam, lam ∈ actualRoleIndices outerRole →
        (native.image lam).toOT.SenderBound (allowedDet native bound lam) (rho lam)) ∧
      (∀ lam choice tape,
        allowedDet native bound lam ((native.image lam).toOT.decode choice tape)) := by
  obtain ⟨decoderBound, hdecoder⟩ := honestDecoder_native_admission native
  obtain ⟨bound, hlarge, hbase⟩ := envelope_with_filler
    decoderBound native.responseWidth native.responseWidth_poly
  obtain ⟨rho, hnegligible, hnonneg, hsender⟩ := strongSender_kernel_envelope_protected
    outerRole bound native.keyWidth_poly native.ot
    (fun lam => programTest (fillerProgram (native.responseWidth lam))) hbase
    (fun _ => security.sender_outer)
  refine ⟨bound, rho, hnegligible, hnonneg, ?_, ?_⟩
  · intro lam hrole
    exact TwoMessageOT.SenderKernelBound.to_deterministic (native.ot lam)
      (AllowedTest bound lam (native.responseWidth lam)) (rho lam) (hsender lam hrole)
  · intro lam choice tape
    exact AllowedTest.mono (hlarge lam) (hdecoder lam choice tape)

/-- Complete native support-menu interface, with no independent support OT.
Its sender and receiver security, as well as every decoder, refer to native.image. -/
theorem native_support (security : NativeSecurity native outerRole imageRole) :
    ∃ bound : Monomial, ∃ rho : Nat → ℝ,
      Negligible rho ∧ NegligibleOnProtectedRoles outerRole rho ∧
      (∀ lam, 0 ≤ rho lam) ∧
      (∀ lam, lam ∈ actualRoleIndices outerRole →
        (native.image lam).toOT.SenderBound (allowedDet native bound lam) (rho lam)) ∧
      (∀ lam choice tape,
        allowedDet native bound lam ((native.image lam).toOT.decode choice tape)) ∧
      (∀ program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          NegligibleOnProtectedRoles outerRole (fun lam =>
            (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
            (native.receiverLaw lam true).kernelAcceptance (programTest (program lam)))) := by
  obtain ⟨bound, rho, hnegligible, hnonneg, hsender, hdecoder⟩ := security.native_support_sender
  exact ⟨bound, rho, hnegligible,
    negligible_implies_negligibleOnProtectedRoles outerRole hnegligible,
    hnonneg, hsender, hdecoder, security.native_support_receiver⟩

end NativeSecurity
end NuSeal.EncodedClassicalOriginalNativeOTSecurity

#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.receiver_outer
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.receiver_image
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.sender_outer
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.sender_image
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.originalRole_bounds
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.native_support_receiver
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.allowedDet
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.native_support_sender
#print axioms NuSeal.EncodedClassicalOriginalNativeOTSecurity.NativeSecurity.native_support
