import Theoretical.Encryption.Encoded.EncodedOriginalInstantiatedConfiguration
import Theoretical.Transfer.Classical.EncodedClassicalOriginalNativePerfectMain

/-! Final conditional main theorem for one completely instantiated honest
configuration. Source/GC role choices, four iO fits, the actual source graph,
its polynomial resource bound, and local source correctness are all derived.
The explicitly selected outer/image OT roles are identity roles, so the sparse
menu exponent for their role upper bound is D=1. Nothing here replaces a role
previously provided to the general NativePerfectMain theorem.

Only the actual native algorithms/evaluator with their original resource,
classical iO/strong OT security and perfect-functionality premises, the polynomial attack,
and the stated external PCP/Karp matrix-decision circuit maps remain inputs. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalInstantiatedMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalQuantumPrograms EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- The actual public-key width of the selected honest configuration. -/
abbrev publicWidth (N : Nat) := EncodedOriginalPayload.originalPublicWidth
  (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N)
  N (ot.keyWidth (otRole N))

/-- Exact fresh-decoder input; only its classical description length is attack data. -/
abbrev freshInputWidth (dWidth : Nat → Nat) (N : Nat) :=
  (publicWidth obfuscate hObfuscate evaluator ot N + dWidth N) +
    payloadWidth (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N) N *
      cipherWidth (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N) N
        (ot.receiverTape (otRole N))
        ((IOFamily.standard obfuscate hObfuscate).nativeCodeWidth
          ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
        (ot.responseWidth (otRole N))

variable {dWidth : Nat → Nat}
  (adversary : ∀ N, ClassicalOracleBackend.Primitive
    (publicWidth obfuscate hObfuscate evaluator ot N) (dWidth N))
  (fresh : ∀ N, ClassicalOracleBackend.Primitive
    (freshInputWidth obfuscate hObfuscate evaluator ot dWidth N) 1)

/-- Exactly the original legal good-mass set for the constructed configuration. -/
def goodMassIndices (Ca da Ce de : Nat) : Set Nat :=
  EncodedClassicalOriginalNativePerfectMain.goodMassIndices ot (IOFamily.standard obfuscate hObfuscate) evaluator
    (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole otRole
    (configuration obfuscate hObfuscate evaluator ot).gcRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
    (configuration obfuscate hObfuscate evaluator ot).sourceGateFits
    (configuration obfuscate hObfuscate evaluator ot).gcInputFits
    (configuration obfuscate hObfuscate evaluator ot).gcGateFits adversary fresh Ca da Ce de

variable
  (hOT : NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)
  (hH : ClassicalOracleBackend.PolynomialFamily adversary)
  (hfresh : ClassicalOracleBackend.PolynomialFamily fresh)
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (C d cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hgcSecurity hPerfect hH hfresh hCa hCe hC hdMenu hcomplete hsound hreduce in
/-- A fully instantiated conditional classical iO/strong OT main theorem. The caller supplies
no honest role functions, capacity-fit certificates, g, m, graph resource bound,
local source correctness, gap sequence or wrapper admission. Honest choices are
already fixed by configuration before H/fresh and the inverse-polynomial thresholds. -/
theorem legal_goodMass_indices_finite :
    (goodMassIndices obfuscate hObfuscate evaluator ot adversary fresh Ca da Ce de).Finite := by
  exact EncodedClassicalOriginalNativePerfectMain.legal_goodMass_indices_finite
    ot (IOFamily.standard obfuscate hObfuscate) evaluator
    (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole otRole
    (configuration obfuscate hObfuscate evaluator ot).gcRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
    (configuration obfuscate hObfuscate evaluator ot).sourceGateFits
    (configuration obfuscate hObfuscate evaluator ot).gcInputFits
    (configuration obfuscate hObfuscate evaluator ot).gcGateFits adversary fresh
    (configuration obfuscate hObfuscate evaluator ot).sourcePolynomial
    otRole_polynomial otRole_polynomial
    (configuration obfuscate hObfuscate evaluator ot).gcPolynomial hH hfresh
    0 (fun N _ _ => roles_lower obfuscate hObfuscate evaluator ot N)
    hOT hsourceSecurity hgcSecurity hPerfect Ca da Ce de hCa hCe
    C d 1 cutoff Ag kg jg hC hdMenu (by decide)
    (fun N _ _ => otRole_upper N) reduce hcomplete hsound hreduce

end NuSeal.EncodedClassicalOriginalInstantiatedMain

#print axioms NuSeal.EncodedClassicalOriginalInstantiatedMain.publicWidth
#print axioms NuSeal.EncodedClassicalOriginalInstantiatedMain.freshInputWidth
#print axioms NuSeal.EncodedClassicalOriginalInstantiatedMain.goodMassIndices
#print axioms NuSeal.EncodedClassicalOriginalInstantiatedMain.legal_goodMass_indices_finite
