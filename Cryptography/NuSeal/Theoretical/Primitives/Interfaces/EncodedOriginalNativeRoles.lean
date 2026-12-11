import Theoretical.Transfer.Encoded.EncodedOriginalClassicalCrypto
import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsDecoder
import Theoretical.Transfer.ProtectedRoleEnvelopes

/-! Actual native OT algorithm data specialized at the original scheme's roles.
Both roles use the same supplied first/sender/decoder programs. Dimensions and
honest laws specialize by definition; security is used only at the genuine
primitive parameter lambda, then transported through the proved role lemmas.
Neither role is replaced by the identity map. -/
noncomputable section
namespace NuSeal.EncodedOriginalNativeRoles
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalQuantumPrograms EncodedOriginalSecurityEnvelopes
open EncodedOriginalPayload hiding Bits

/-- Actual classical OT data with the original finite resource requirements.
There are no sender/receiver security fields in this record. -/
structure OTFamily where
  receiverTape : Nat → Nat
  senderTape : Nat → Nat
  keyWidth : Nat → Nat
  responseWidth : Nat → Nat
  programs : ∀ lam, EncodedOTPrograms.Programs
    (receiverTape lam) (senderTape lam) (keyWidth lam) (responseWidth lam)
  correct : ∀ lam, (programs lam).Correct
  receiverTape_poly : PolynomiallyBounded receiverTape
  senderTape_poly : PolynomiallyBounded senderTape
  keyWidth_poly : PolynomiallyBounded keyWidth
  responseWidth_poly : PolynomiallyBounded responseWidth
  firstGates_poly : PolynomiallyBounded (fun lam => (programs lam).firstCircuit.gates)
  senderGates_poly : PolynomiallyBounded (fun lam => (programs lam).senderCircuit.gates)
  decoderGates_poly : PolynomiallyBounded (fun lam => (programs lam).decoderCircuit.gates)

namespace OTFamily

def ot (native : OTFamily) (lam : Nat) :=
  (native.programs lam).toOT (native.correct lam)

def image (native : OTFamily) (lam : Nat) :=
  (native.programs lam).toCircuitOT (native.correct lam)

@[simp] theorem image_toOT (native : OTFamily) (lam : Nat) :
    (native.image lam).toOT = native.ot lam := rfl

/-- Resource composition constructs the actual original-index algorithm family.
It introduces no assertion about security at the original index. -/
def along (native : OTFamily) (role : Nat → Nat) (hrole : PolynomiallyBounded role) : OTFamily where
  receiverTape N := native.receiverTape (role N)
  senderTape N := native.senderTape (role N)
  keyWidth N := native.keyWidth (role N)
  responseWidth N := native.responseWidth (role N)
  programs N := native.programs (role N)
  correct N := native.correct (role N)
  receiverTape_poly := polynomiallyBounded_comp native.receiverTape_poly hrole
  senderTape_poly := polynomiallyBounded_comp native.senderTape_poly hrole
  keyWidth_poly := polynomiallyBounded_comp native.keyWidth_poly hrole
  responseWidth_poly := polynomiallyBounded_comp native.responseWidth_poly hrole
  firstGates_poly := polynomiallyBounded_comp native.firstGates_poly hrole
  senderGates_poly := polynomiallyBounded_comp native.senderGates_poly hrole
  decoderGates_poly := polynomiallyBounded_comp native.decoderGates_poly hrole

@[simp] theorem along_programs (native : OTFamily) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) (N : Nat) :
    (native.along role hrole).programs N = native.programs (role N) := rfl

@[simp] theorem along_ot (native : OTFamily) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) (N : Nat) :
    (native.along role hrole).ot N = native.ot (role N) := rfl

@[simp] theorem along_image (native : OTFamily) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) (N : Nat) :
    (native.along role hrole).image N = native.image (role N) := rfl

/-- Build the original honest-program record using the same native OT for the
outer and image roles. Only the separately supplied original gcIO/H/fresh code
is added. Every input/output width is the corresponding native specialization. -/
def originalPrograms (native : OTFamily) (outerRole imageRole : Nat → Nat)
    {s a m N codeWidth dWidth : Nat} (g : Compiler.EvaluatorGraph s a m)
    (gcIO : ClassicalOracleBackend.Primitive
      (descriptorWidth g N (native.receiverTape (imageRole N)) (native.keyWidth (imageRole N))
        (native.programs (imageRole N)).firstCircuit.gates) codeWidth)
    (adversary : QuantumOracleBackend.Primitive
      (originalPublicWidth g N (native.keyWidth (outerRole N))) dWidth)
    (fresh : QuantumOracleBackend.Primitive
      ((originalPublicWidth g N (native.keyWidth (outerRole N))+dWidth)+
        payloadWidth g N*cipherWidth g N (native.receiverTape (imageRole N)) codeWidth
          (native.responseWidth (outerRole N))) 1) :
    EncodedOriginalClassicalCrypto.Programs g N
      (native.receiverTape (imageRole N)) (native.keyWidth (imageRole N))
      (native.programs (imageRole N)).firstCircuit.gates
      (native.receiverTape (outerRole N)) (native.senderTape (outerRole N))
      (native.keyWidth (outerRole N)) codeWidth (native.responseWidth (outerRole N)) dWidth where
  outer := native.programs (outerRole N)
  gcIO := gcIO
  adversary := adversary
  fresh := fresh

/-- The honest image decoder remains actual classical NAND code at this role;
one original-index monomial covers every hardwired choice and receiver tape. -/
theorem honestDecoder_along (native : OTFamily) (role : Nat → Nat) (hrole : PolynomiallyBounded role) :
    ∃ bound : Monomial, ∀ N choice tape,
      AllowedTest bound N (native.responseWidth (role N))
        (fun response => pure ((native.image (role N)).toOT.decode choice tape response)) := by
  exact EncodedOriginalPrimitiveAdmissions.imageDecoder_family
    (fun N => native.programs (role N)) (fun N => native.correct (role N))
    (polynomiallyBounded_comp native.receiverTape_poly hrole)
    (polynomiallyBounded_comp native.responseWidth_poly hrole)
    (polynomiallyBounded_comp native.decoderGates_poly hrole)

/-- Honest receiver challenge laws come from the native first-message code. -/
def receiverLaw (native : OTFamily) (lam : Nat) (choice : Bool) :
    FiniteRealLaw (Bits (native.keyWidth lam)) :=
  (uniform (Bits (native.receiverTape lam))).map ((native.ot lam).first choice)

/-- Native receiver security, an actual filler-program envelope, and role
transport derive the exact original receiver comparison. No security premise
about a newly named original-index program family is assumed. -/
theorem receiver_from_native_security
    (native : OTFamily) (bound : Monomial) (role : Nat → Nat) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : ∀ program : QuantumOracleBackend.Family native.keyWidth (fun _ => 1),
      QuantumOracleBackend.PolynomialFamily program →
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
  apply ProtectedRoleEnvelopes.kernelComparison_role bound role
    (fun lam => native.receiverLaw lam false) (fun lam => native.receiverLaw lam true)
    primitiveGap hlegal (hrole N hlegal hcutoff)
  intro test htest
  exact hcomparison (role N) ⟨N,hlegal,rfl⟩ test (AllowedTest.mono (hlarge (role N)) htest)

/-- Native strong sender security fixes slots before payload/test families.
The original outer SenderKernelBound and image SenderBound follow together,
using the very same effective slot and actual native sender law. -/
theorem sender_from_native_security
    (native : OTFamily) (bound : Monomial) (role : Nat → Nat) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : ∀ keys : ∀ lam, Bits (native.keyWidth lam), ∃ slots : Nat → Bool,
      ∀ payload payload' : Nat → Bool → Bool,
        (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
        ∀ program : QuantumOracleBackend.Family native.responseWidth (fun _ => 1),
          QuantumOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles role (fun lam =>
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
  have hkernel := ProtectedRoleEnvelopes.senderKernelBound_role bound role native.ot primitiveGap
    hlegal (hrole N hlegal hcutoff) hprimitive
  exact ⟨hkernel, TwoMessageOT.SenderKernelBound.to_deterministic (native.ot (role N)) _ _ hkernel⟩

end OTFamily
end NuSeal.EncodedOriginalNativeRoles

#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.ot
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.image
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.image_toOT
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.along
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.along_programs
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.along_ot
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.along_image
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.originalPrograms
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.honestDecoder_along
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.receiverLaw
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.receiver_from_native_security
#print axioms NuSeal.EncodedOriginalNativeRoles.OTFamily.sender_from_native_security
