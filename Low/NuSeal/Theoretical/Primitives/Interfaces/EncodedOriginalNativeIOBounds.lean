import Theoretical.Primitives.Interfaces.EncodedOriginalNativeIOData
import Theoretical.Transfer.ProtectedRoleEnvelopes

/-! Genuine native iO security for the concretely constructed original source
and garbling programs. Ordinary native code has one fixed three-output envelope
at lambda. Original roles only select that same algorithm; checked preprocessing
supplies literal descriptors and preserves every native input/output bit.
No new security premise is asserted for independently supplied local iO code. -/
noncomputable section
namespace NuSeal.EncodedOriginalNativeIOBounds
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalSecurityEnvelopes EncodedNativeIOFraming EncodedSourceIOPins UniversalNand
set_option maxHeartbeats 1000000

namespace IOFamily

abbrev Executable (native : IOFamily) (lam : Nat) :=
  EncodedNativeIOFraming.NativeExecutable (native.nativeInputs lam) (native.nativeGates lam)

/-- One actual native zero program supplies the harmless finite-prefix context. -/
def baseExecutable (native : IOFamily) (lam : Nat) : native.Executable lam :=
  fun _ => EncodedIOCircuitEnvelope.zeroCode (native.seed lam) (native.three_le_gates lam)

/-- The accepted native iO premise, at its genuine parameter lambda. Circuit
pairs may be named nonuniformly, must have equal actual size and all-input
functions, and testers are actual polynomial finite-gate programs. -/
def SecureOn (native : IOFamily) (role : Nat → Nat) : Prop :=
  ∀ left right : ∀ lam, native.Executable lam,
    PolynomiallyBounded (fun lam => vectorSize (left lam)) →
    PolynomiallyBounded (fun lam => vectorSize (right lam)) →
    (∀ lam, vectorSize (left lam) = vectorSize (right lam)) →
    (∀ lam, vectorRun (left lam) = vectorRun (right lam)) →
    ∀ program : QuantumOracleBackend.Family native.nativeCodeWidth (fun _ => 1),
      QuantumOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles role (fun lam =>
        ((native.obfuscate lam).law (codeVectorBits (left lam))).kernelAcceptance (programTest (program lam)) -
        ((native.obfuscate lam).law (codeVectorBits (right lam))).kernelAcceptance (programTest (program lam)))

/-- One negligible native envelope covers every actual native code pair and
all bounded testers, including all original contexts sharing one lambda. -/
theorem native_envelope (native : IOFamily) (role : Nat → Nat) (bound : Monomial)
    (hsecurity : native.SecureOn role) :
    ∃ delta : Nat → ℝ, Negligible delta ∧ (∀ lam, 0 ≤ delta lam) ∧
      ∀ lam, lam ∈ actualRoleIndices role → ∀ left right : native.Executable lam,
        vectorSize left = vectorSize right → vectorRun left = vectorRun right →
          KernelComparison (AllowedTest bound lam (native.nativeCodeWidth lam)) (delta lam)
            ((native.obfuscate lam).law (codeVectorBits left))
            ((native.obfuscate lam).law (codeVectorBits right)) := by
  obtain ⟨enlarged, hlarge, hbase⟩ := envelope_with_filler bound
    native.nativeCodeWidth native.nativeCodeWidth_poly
  obtain ⟨sizeBound,hsize⟩ := polynomiallyBounded_mul (polynomiallyBounded_const 3) native.nativeGates_poly
  obtain ⟨delta,hdecay,hnonneg,hbound⟩ := equalFunctionIO_envelope_protected role enlarged
    (fun lam (code : native.Executable lam) => vectorRun code)
    (fun lam (code : native.Executable lam) => vectorSize code)
    sizeBound (fun lam code => by simpa only [native_size] using hsize lam)
    (fun lam code => (native.obfuscate lam).law (codeVectorBits code)) native.baseExecutable
    (fun lam => programTest (fillerProgram (native.nativeCodeWidth lam))) hbase hsecurity
  exact ⟨delta,hdecay,hnonneg,fun lam hrole left right hs hr test ht =>
    hbound lam hrole left right hs hr test (AllowedTest.mono (hlarge lam) ht)⟩

/-- Exact original SourceIOBound for sourceProgram constructed from the native
Obf. Input/gate fits are public representation budgets; all law identities and
full-function preservation are the checked concrete framing theorems. -/
theorem source_security (native : IOFamily) (role : Nat → Nat)
    {n t : Nat → Nat} (seed : ∀ N, Fin (n N))
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+t N ≤ native.nativeGates (role N))
    (bound : Monomial) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : native.SecureOn role) :
    ∃ delta : Nat → ℝ, Negligible delta ∧ ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      SourceIOBound (SourcePaddingCircuit.run (ell := n N) (gates := t N)) SourcePaddingCircuit.size
        (fun code => (native.sourceProgram role seed inputFits gateFits N).law code.serialize.bits)
        (AllowedTest bound N (native.nativeCodeWidth (role N))) (delta N) := by
  obtain ⟨nativeGap,hdecay,_,hcomparison⟩ := native.native_envelope role bound hsecurity
  refine ⟨ProtectedRoleEnvelopes.originalRoleGap role nativeGap,
    ProtectedRoleEnvelopes.negligible_originalRoleGap role nativeGap
      (negligible_implies_negligibleOnProtectedRoles role hdecay) cutoff hrole, ?_⟩
  intro N hlegal hcutoff left right _ hequal test htest
  rw [ProtectedRoleEnvelopes.originalRoleGap_eq role nativeGap hlegal]
  have h := hcomparison (role N) ⟨N,hlegal,rfl⟩
    (sourceCode (seed N) (inputFits N) (gateFits N) left)
    (sourceCode (seed N) (inputFits N) (gateFits N) right)
    (by simp only [native_size])
    ((sourceCode_equal_functions_iff (seed N) (inputFits N) (gateFits N) left right).mpr hequal)
    test (allowedTest_role bound (hrole N hlegal hcutoff) htest)
  simpa only [sourceProgram_law] using h

/-- Exact original gcIO NandIOBound, retaining equality of all three runBits
outputs. It concerns the actual gcProgram from the same native Obf family. -/
theorem gc_security (native : IOFamily) (role : Nat → Nat)
    {a r k fg cg : Nat → Nat} (seed : ∀ N, Fin (a N*(1+r N)))
    (inputFits : ∀ N, a N*(1+r N) ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+GarblingCircuit.gateCapacity (a N) (k N) 2 (fg N) (cg N) ≤
      native.nativeGates (role N))
    (bound : Monomial) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N)
    (hsecurity : native.SecureOn role) :
    ∃ delta : Nat → ℝ, Negligible delta ∧ ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      GarblingCircuit.NandIOBound
        (fun code : GarblingCircuit.Executable (a N) (r N) (k N) 2 (fg N) (cg N) =>
          (native.gcProgram role seed inputFits gateFits N).law (GarblingCircuit.description code))
        (AllowedTest bound N (native.nativeCodeWidth (role N))) (delta N) := by
  obtain ⟨nativeGap,hdecay,_,hcomparison⟩ := native.native_envelope role bound hsecurity
  refine ⟨ProtectedRoleEnvelopes.originalRoleGap role nativeGap,
    ProtectedRoleEnvelopes.negligible_originalRoleGap role nativeGap
      (negligible_implies_negligibleOnProtectedRoles role hdecay) cutoff hrole, ?_⟩
  intro N hlegal hcutoff left right _ hequal test htest
  rw [ProtectedRoleEnvelopes.originalRoleGap_eq role nativeGap hlegal]
  have h := hcomparison (role N) ⟨N,hlegal,rfl⟩
    (gcCode (seed N) (inputFits N) (gateFits N) left)
    (gcCode (seed N) (inputFits N) (gateFits N) right)
    (by simp only [native_size])
    (gcCode_gc_equal_functions (seed N) (inputFits N) (gateFits N) left right hequal)
    test (allowedTest_role bound (hrole N hlegal hcutoff) htest)
  change |((native.gcProgram role seed inputFits gateFits N).law (codeVectorBits left)).kernelAcceptance test -
    ((native.gcProgram role seed inputFits gateFits N).law (codeVectorBits right)).kernelAcceptance test| ≤ _
  simpa only [gcProgram_law] using h

end IOFamily
end NuSeal.EncodedOriginalNativeIOBounds

#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.Executable
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.baseExecutable
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.SecureOn
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.native_envelope
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.source_security
#print axioms NuSeal.EncodedOriginalNativeIOBounds.IOFamily.gc_security
