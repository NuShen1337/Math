import Theoretical.Primitives.Interfaces.EncodedOriginalNativeRoles
import Theoretical.Transfer.Classical.EncodedClassicalOriginalSecurityEnvelopes
import Theoretical.Transfer.FiniteFamilyResourceEnvelope

/-! Native OT role security for genuine classical fair-tape NAND testers.
Honest OT data and all laws are the same previously constructed programs.
The proof uses classical admission directly, without weakening a quantum
security premise or assuming a quantum-to-classical realization converse. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalNativeOTRoles
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
open EncodedClassicalOriginalSecurityEnvelopes EncodedOriginalNativeRoles

/-- Native receiver security, an actual filler-program envelope, and role
transport derive the exact original receiver comparison. No security premise
about a newly named original-index program family is assumed. -/
theorem receiver_from_native_security
    (native : OTFamily) (bound : Monomial) (role : Nat → Nat) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : ∀ program : ClassicalOracleBackend.Family native.keyWidth (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program →
        NegligibleOnProtectedRoles role (fun lam =>
          (native.receiverLaw lam false).kernelAcceptance (programTest (program lam)) -
          (native.receiverLaw lam true).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      KernelComparison (AllowedTest bound N (native.keyWidth (role N))) (rho N)
        (native.receiverLaw (role N) false) (native.receiverLaw (role N) true) := by
  obtain ⟨enlarged, hlarge, hbase⟩ := envelope_with_filler bound native.keyWidth native.keyWidth_poly
  obtain ⟨primitiveGap, hdecay, _, hcomparison⟩ := receiver_kernel_envelope_protected role enlarged
    (fun lam => native.receiverLaw lam false) (fun lam => native.receiverLaw lam true)
    (fun lam => programTest (fillerProgram (native.keyWidth lam))) hbase hsecurity
  refine ⟨ProtectedRoleEnvelopes.originalRoleGap role primitiveGap,
    ProtectedRoleEnvelopes.negligible_originalRoleGap role primitiveGap
      (negligible_implies_negligibleOnProtectedRoles role hdecay) cutoff hrole, ?_⟩
  intro N hlegal hcutoff
  rw [ProtectedRoleEnvelopes.originalRoleGap_eq role primitiveGap hlegal]
  intro test htest
  exact hcomparison (role N) ⟨N,hlegal,rfl⟩ test
    (AllowedTest.mono (hlarge (role N)) (allowedTest_role bound (hrole N hlegal hcutoff) htest))

/-- Native strong sender security fixes slots before payload/test families.
The original outer SenderKernelBound and image SenderBound follow together,
using the very same effective slot and actual native sender law. -/
theorem sender_from_native_security
    (native : OTFamily) (bound : Monomial) (role : Nat → Nat) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : ∀ keys : ∀ lam, Bits (native.keyWidth lam), ∃ slots : Nat → Bool,
      ∀ payload payload' : Nat → Bool → Bool,
        (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
        ∀ program : ClassicalOracleBackend.Family native.responseWidth (fun _ => 1),
          ClassicalOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles role (fun lam =>
            ((native.ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance (programTest (program lam)) -
            ((native.ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      (native.ot (role N)).SenderKernelBound (AllowedTest bound N (native.responseWidth (role N))) (rho N) ∧
      (native.image (role N)).toOT.SenderBound
        (fun test => AllowedTest bound N (native.responseWidth (role N)) (fun response => pure (test response)))
        (rho N) := by
  obtain ⟨enlarged, hlarge, hbase⟩ := envelope_with_filler bound native.responseWidth native.responseWidth_poly
  obtain ⟨primitiveGap, hdecay, _, hcomparison⟩ := strongSender_kernel_envelope_protected role enlarged
    native.keyWidth_poly native.ot
    (fun lam => programTest (fillerProgram (native.responseWidth lam))) hbase (fun _ => hsecurity)
  refine ⟨ProtectedRoleEnvelopes.originalRoleGap role primitiveGap,
    ProtectedRoleEnvelopes.negligible_originalRoleGap role primitiveGap
      (negligible_implies_negligibleOnProtectedRoles role hdecay) cutoff hrole, ?_⟩
  intro N hlegal hcutoff
  have hprimitive : (native.ot (role N)).SenderKernelBound
      (AllowedTest bound (role N) (native.responseWidth (role N))) (primitiveGap (role N)) := by
    intro key
    obtain ⟨slot,hslot⟩ := hcomparison (role N) ⟨N,hlegal,rfl⟩ key
    exact ⟨slot, fun payload payload' hequal test htest =>
      hslot payload payload' hequal test (AllowedTest.mono (hlarge (role N)) htest)⟩
  have hkernel : (native.ot (role N)).SenderKernelBound
      (AllowedTest bound N (native.responseWidth (role N)))
      (ProtectedRoleEnvelopes.originalRoleGap role primitiveGap N) := by
    rw [ProtectedRoleEnvelopes.originalRoleGap_eq role primitiveGap hlegal]
    intro key
    obtain ⟨slot,hslot⟩ := hprimitive key
    exact ⟨slot, fun payload payload' hequal test htest =>
      hslot payload payload' hequal test (allowedTest_role bound (hrole N hlegal hcutoff) htest)⟩
  exact ⟨hkernel, TwoMessageOT.SenderKernelBound.to_deterministic (native.ot (role N)) _ _ hkernel⟩

/-- The response-only honest decoder is actual classical NAND syntax, with
its fixed choice/tape constants charged in the complete measured resource. -/
theorem fixedDecoderClassical_polynomialFamily
    (native : OTFamily) (choice : Nat → Bool) (tape : ∀ lam, Bits (native.receiverTape lam)) :
    ClassicalOracleBackend.PolynomialFamily
      (fun lam => (native.programs lam).fixedDecoderClassical (choice lam) (tape lam)) := by
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
    (fun lam => (native.programs lam).fixedDecoderClassical (choice lam) (tape lam))
    native.responseWidth_poly (polynomiallyBounded_const 1) (polynomiallyBounded_const 1)
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 3)
        (polynomiallyBounded_add (polynomiallyBounded_const 1) native.receiverTape_poly))
      native.decoderGates_poly)
  intro lam
  exact (native.programs lam).fixedDecoderClassical_gates_le (choice lam) (tape lam)

/-- One actual classical resource envelope precedes every native index, choice
and receiver tape. The literal honest deterministic decoder is retained. -/
theorem honestDecoder_native_admission (native : OTFamily) :
    ∃ bound : Monomial, ∀ lam choice tape,
      AllowedTest bound lam (native.responseWidth lam)
        (fun response => pure ((native.image lam).toOT.decode choice tape response)) := by
  have hselected : ∀ selected : ∀ lam, Bool × Bits (native.receiverTape lam),
      PolynomiallyBounded (fun lam => ClassicalOracleBackend.measuredResource
        ((native.programs lam).fixedDecoderClassical (selected lam).1 (selected lam).2)) := by
    intro selected
    exact fixedDecoderClassical_polynomialFamily native
      (fun lam => (selected lam).1) (fun lam => (selected lam).2)
  obtain ⟨bound,hbound⟩ := FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun lam => Bool × Bits (native.receiverTape lam))
    (fun lam selected => ClassicalOracleBackend.measuredResource
      ((native.programs lam).fixedDecoderClassical selected.1 selected.2)) hselected
  refine ⟨bound, fun lam choice tape =>
    ⟨(native.programs lam).fixedDecoderClassical choice tape, hbound lam (choice,tape), ?_⟩⟩
  intro response
  rw [EncodedOTPrograms.Programs.fixedDecoderClassical_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, expect_pure]
  rfl

end NuSeal.EncodedClassicalOriginalNativeOTRoles

#print axioms NuSeal.EncodedClassicalOriginalNativeOTRoles.receiver_from_native_security
#print axioms NuSeal.EncodedClassicalOriginalNativeOTRoles.sender_from_native_security
#print axioms NuSeal.EncodedClassicalOriginalNativeOTRoles.fixedDecoderClassical_polynomialFamily
#print axioms NuSeal.EncodedClassicalOriginalNativeOTRoles.honestDecoder_native_admission
