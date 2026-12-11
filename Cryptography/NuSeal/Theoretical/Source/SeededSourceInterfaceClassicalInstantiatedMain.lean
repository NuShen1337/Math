import Theoretical.Transfer.Classical.EncodedClassicalOriginalInstantiatedMain
import Theoretical.Source.SeededSourceInterfaceClassicalNativePerfectMain

/-! Thin internally seeded source-map adapter for the original classical root.
All runtime algorithms, security experiments, key widths, and success events
are imported unchanged. Only the reduction frontend sees the internal false
wire; the primitive receiver still accepts its original k-bit input, including
k = 0. Completeness and soundness apply on that seeded input only.
The original measured-resource and all-menu gate bounds remain explicit. -/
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

variable {dWidth : Nat → Nat}
  (adversary : ∀ N, ClassicalOracleBackend.Primitive
    (publicWidth obfuscate hObfuscate evaluator ot N) (dWidth N))
  (fresh : ∀ N, ClassicalOracleBackend.Primitive
    (freshInputWidth obfuscate hObfuscate evaluator ot dWidth N) 1)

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
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam+1)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hgcSecurity hPerfect hH hfresh hCa hCe hC hdMenu hcomplete hsound hreduce in
/-- A fully instantiated conditional classical iO/strong OT main theorem. The caller supplies
no honest role functions, capacity-fit certificates, g, m, graph resource bound,
local source correctness, gap sequence or wrapper admission. Honest choices are
already fixed by configuration before H/fresh and the inverse-polynomial thresholds. -/
theorem seeded_legal_goodMass_indices_finite :
    (goodMassIndices obfuscate hObfuscate evaluator ot adversary fresh Ca da Ce de).Finite := by
  exact EncodedClassicalOriginalNativePerfectMain.seeded_legal_goodMass_indices_finite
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

#print axioms NuSeal.EncodedClassicalOriginalInstantiatedMain.seeded_legal_goodMass_indices_finite
