import Theoretical.Encryption.Encoded.EncodedOriginalInstantiatedConfiguration
import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalNative

/-! The original encoded-search T4 root for one honest native configuration.
The source role, source evaluator graph, source capacity fits, and identity OT
role are fixed by the existing honest-only Configuration before the searcher.
The native classical iO/OT premises, actual polynomial classical search code, perfect evaluator,
and explicit external PCP/Karp NAND decision maps remain conditional inputs.
The classical inclusion below is only an exact finite-law interface.
No Q-security, GC-security, graph-size, role, fit, or wrapper-admission premise is added. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalInstantiatedMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- Public input width is determined by the honest configuration alone. -/
abbrev publicWidth (N : Nat) := EncodedOriginalPayload.originalPublicWidth
  (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N)
  N (ot.keyWidth (otRole N))

/-- One actual classical fair-tape NAND search program with the original finite witness output. -/
abbrev Searcher (N : Nat) := EncodedOriginalSearchClassicalPrograms.Searcher
  (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N)
  N (ot.keyWidth (otRole N))

variable (search : ∀ N, Searcher obfuscate hObfuscate evaluator ot N)

/-- The same native source Obf and evaluator, transported to an original index. -/
abbrev originalData (N : Nat) (hN : 16 ≤ N) :=
  EncodedOriginalSearchClassicalAdmissions.originalData
    (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N)) search
    (EncodedOriginalSearchClassicalNative.sourceAlgorithms (IOFamily.standard obfuscate hObfuscate)
      (configuration obfuscate hObfuscate evaluator ot).sourceRole
      (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
      (configuration obfuscate hObfuscate evaluator ot).sourceGateFits)
    (fun N => ot.correct (otRole N)) N hN

/-- Average search success on the entire original fullKeyGen public law. -/
def fullKeyGenSuccess (N : Nat) (hN : 16 ≤ N) : ℝ :=
  let data := originalData obfuscate hObfuscate evaluator ot search N hN
  ((OriginalAlgorithms.fullKeyGen N hN data.graph
      (OuterRT := Bits (ot.receiverTape (otRole N)))
      (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))).map
    (OriginalAlgorithms.publicProjection N hN data.graph (data.ot.toOT data.correct).first)).kernelAcceptance
      (EncodedOriginalSearchPublicT.test data.graph N (ot.keyWidth (otRole N)) (QuantumOracleBackend.fromClassical data.search).law)

/-- Exact identification with the native T4 success quantity. -/
theorem fullKeyGenSuccess_eq_native (N : Nat) (hN : 16 ≤ N) :
    fullKeyGenSuccess obfuscate hObfuscate evaluator ot search N hN =
      EncodedOriginalSearchClassicalEventual.successAt
        (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot)
        (fun N => ot.programs (otRole N)) search
        (EncodedOriginalSearchClassicalNative.sourceAlgorithms (IOFamily.standard obfuscate hObfuscate)
          (configuration obfuscate hObfuscate evaluator ot).sourceRole
          (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
          (configuration obfuscate hObfuscate evaluator ot).sourceGateFits)
        (fun N => ot.correct (otRole N)) N hN := by
  exact (EncodedOriginalSearchReduction.success_fullKeyGen hN
    (originalData obfuscate hObfuscate evaluator ot search N hN).graph
    (EncodedOriginalSearchSource.typedSourceIO hN
      (QuantumOracleBackend.fromClassical
        (originalData obfuscate hObfuscate evaluator ot search N hN).source))
    ((originalData obfuscate hObfuscate evaluator ot search N hN).ot.toOT
      (originalData obfuscate hObfuscate evaluator ot search N hN).correct).first
    (QuantumOracleBackend.fromClassical
      (originalData obfuscate hObfuscate evaluator ot search N hN).search).law).symm

/-- Legal indices having the stated average fullKeyGen search success. -/
def successIndices (Ce de : Nat) : Set Nat :=
  {N | ∃ hlegal : ActualRoleLegalIndex N,
    (inverseThreshold Ce de N : ℝ) ≤
      fullKeyGenSuccess obfuscate hObfuscate evaluator ot search N hlegal.1}

variable
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn
    (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (Ce de : Nat) (hCe : 0 < Ce)
  (C d cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hPerfect hsearch hCe hC hdMenu hcomplete hsound hreduce in
/-- Instantiated conditional T4: no caller-selected roles, Fits, g, m or hm. -/
theorem legal_average_search_indices_finite :
    (successIndices obfuscate hObfuscate evaluator ot search Ce de).Finite := by
  have hfinite := EncodedOriginalSearchClassicalNative.legal_average_search_indices_finite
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
/-- Explicit original fullKeyGen root for encoded finite classical search code. -/
theorem legal_average_fullKeyGen_search_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenSuccess obfuscate hObfuscate evaluator ot search N hlegal.1}.Finite := by
  exact legal_average_search_indices_finite obfuscate hObfuscate evaluator ot search
    hOT hsourceSecurity hPerfect hsearch Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce

end NuSeal.EncodedOriginalSearchClassicalInstantiatedMain

#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.originalData
#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.fullKeyGenSuccess
#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.fullKeyGenSuccess_eq_native
#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.legal_average_search_indices_finite
#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.legal_average_fullKeyGen_search_indices_finite
