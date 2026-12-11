import Theoretical.Transfer.Encoded.EncodedOriginalSearchInstantiatedMain
import Theoretical.Source.SeededSourceInterfaceQuantumSearchNative

/-! Thin internally seeded source-map adapter. Original runtime definitions,
security experiments, key widths, and success events are imported unchanged.
Only the source reduction sees the internally appended false wire. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalSearchInstantiatedMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

variable (search : ∀ N, Searcher obfuscate hObfuscate evaluator ot N)

variable
  (hOT : NativeSecurity ot otRole otRole)
  (hsourceSecurity : (IOFamily.standard obfuscate hObfuscate).SecureOn
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hsearch : QuantumOracleBackend.PolynomialFamily search)
  (Ce de : Nat) (hCe : 0 < Ce)
  (C d cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam+1)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hPerfect hsearch hCe hC hdMenu hcomplete hsound hreduce in
/-- Instantiated conditional T4: no caller-selected roles, Fits, g, m or hm. -/
theorem seeded_legal_average_search_indices_finite :
    (successIndices obfuscate hObfuscate evaluator ot search Ce de).Finite := by
  have hfinite := EncodedOriginalSearchNative.seeded_legal_average_search_indices_finite
    ot (IOFamily.standard obfuscate hObfuscate) evaluator
    (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
    (configuration obfuscate hObfuscate evaluator ot).sourceGateFits search
    (configuration obfuscate hObfuscate evaluator ot).sourcePolynomial
    otRole_polynomial hsearch 0
    (fun N _ _ => ⟨(configuration obfuscate hObfuscate evaluator ot).sourceLower N,
      otRole_lower N⟩)
    hOT hsourceSecurity hPerfect Ce de hCe C d 1 cutoff Ag kg jg hC hdMenu (by decide)
    (fun N _ _ => otRole_upper N) reduce hcomplete hsound hreduce
  apply hfinite.subset
  intro N hN
  obtain ⟨hlegal,hsuccess⟩ := hN
  exact ⟨hlegal, (fullKeyGenSuccess_eq_native obfuscate hObfuscate evaluator ot search
    N hlegal.1) ▸ hsuccess⟩

include hOT hsourceSecurity hPerfect hsearch hCe hC hdMenu hcomplete hsound hreduce in
/-- Explicit original fullKeyGen root for encoded finite Q search code. -/
theorem seeded_legal_average_fullKeyGen_search_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenSuccess obfuscate hObfuscate evaluator ot search N hlegal.1}.Finite := by
  exact seeded_legal_average_search_indices_finite obfuscate hObfuscate evaluator ot search
    hOT hsourceSecurity hPerfect hsearch Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce

end NuSeal.EncodedOriginalSearchInstantiatedMain

#print axioms NuSeal.EncodedOriginalSearchInstantiatedMain.seeded_legal_average_search_indices_finite
#print axioms NuSeal.EncodedOriginalSearchInstantiatedMain.seeded_legal_average_fullKeyGen_search_indices_finite
