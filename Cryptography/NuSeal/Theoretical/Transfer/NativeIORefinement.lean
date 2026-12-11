import Theoretical.Primitives.PrimitiveLawRefinement
import Theoretical.Transfer.Classical.EncodedClassicalOriginalNativeIOBounds

/-! # Reference iO games imply the actual native role premises

The reference game is stated for all primitive indices and equal-size,
all-input-equal circuit families. The executable native obfuscator may be
within eIO of the reference law on every input circuit. The proved loss is
2*eIO; source and garbling roles are restrictions of the same primitive,
not separately postulated cryptographic objects.
-/
namespace NuSeal.NativeIORefinement
open EncodedOracleDAG FiniteRealLaw WrapperResources PrimitiveLawRefinement
open EncodedOriginalNativeIOBounds EncodedNativeIOFraming EncodedSourceIOPins UniversalNand

abbrev ReferenceLaw (native : IOFamily) :=
  ∀ lam, native.Executable lam → FiniteRealLaw (Bits (native.nativeCodeWidth lam))

def Refines (native : IOFamily) (reference : ReferenceLaw native) (eIO : Nat → ℝ) : Prop :=
  ∀ lam code, totalVariation ((native.obfuscate lam).law (codeVectorBits code))
    (reference lam code) ≤ eIO lam

def SecureClassical {native : IOFamily} (reference : ReferenceLaw native) : Prop :=
  ∀ left right : ∀ lam, native.Executable lam,
    PolynomiallyBounded (fun lam => vectorSize (left lam)) →
    PolynomiallyBounded (fun lam => vectorSize (right lam)) →
    (∀ lam, vectorSize (left lam) = vectorSize (right lam)) →
    (∀ lam, vectorRun (left lam) = vectorRun (right lam)) →
    ∀ program : ClassicalOracleBackend.Family native.nativeCodeWidth (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program → Negligible (fun lam =>
        (reference lam (left lam)).kernelAcceptance
          (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)) -
        (reference lam (right lam)).kernelAcceptance
          (EncodedClassicalOriginalSecurityEnvelopes.programTest (program lam)))

def SecureQuantum {native : IOFamily} (reference : ReferenceLaw native) : Prop :=
  ∀ left right : ∀ lam, native.Executable lam,
    PolynomiallyBounded (fun lam => vectorSize (left lam)) →
    PolynomiallyBounded (fun lam => vectorSize (right lam)) →
    (∀ lam, vectorSize (left lam) = vectorSize (right lam)) →
    (∀ lam, vectorRun (left lam) = vectorRun (right lam)) →
    ∀ program : QuantumOracleBackend.Family native.nativeCodeWidth (fun _ => 1),
      QuantumOracleBackend.PolynomialFamily program → Negligible (fun lam =>
        (reference lam (left lam)).kernelAcceptance
          (EncodedOriginalSecurityEnvelopes.programTest (program lam)) -
        (reference lam (right lam)).kernelAcceptance
          (EncodedOriginalSecurityEnvelopes.programTest (program lam)))

theorem Refines.toClassical {native : IOFamily} {reference : ReferenceLaw native}
    {eIO : Nat → ℝ} (h : Refines native reference eIO)
    (hs : SecureClassical reference) (he : Negligible eIO) (role : Nat → Nat) :
    EncodedClassicalOriginalNativeIOBounds.SecureOn native role := by
  intro left right hl hr hsize hrun program hp
  apply negligible_implies_negligibleOnProtectedRoles role
  apply negligible_refinement (hs left right hl hr hsize hrun program hp) he he
  intro lam
  exact gap_refinement _ _ _ _ _ _ _ (h lam (left lam)) (h lam (right lam))

theorem Refines.toQuantum {native : IOFamily} {reference : ReferenceLaw native}
    {eIO : Nat → ℝ} (h : Refines native reference eIO)
    (hs : SecureQuantum reference) (he : Negligible eIO) (role : Nat → Nat) :
    native.SecureOn role := by
  intro left right hl hr hsize hrun program hp
  apply negligible_implies_negligibleOnProtectedRoles role
  apply negligible_refinement (hs left right hl hr hsize hrun program hp) he he
  intro lam
  exact gap_refinement _ _ _ _ _ _ _ (h lam (left lam)) (h lam (right lam))

end NuSeal.NativeIORefinement
