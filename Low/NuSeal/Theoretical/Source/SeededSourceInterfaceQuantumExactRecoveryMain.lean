import Theoretical.Recovery.EncodedExactRecoveryMain
import Theoretical.Source.SeededSourceInterfaceQuantumSearchInstantiatedMain

/-! Thin internally seeded source-map adapter. Original runtime definitions,
security experiments, key widths, and success events are imported unchanged.
Only the source reduction sees the internally appended false wire. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedExactRecoveryMain
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedExactRecovery
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

attribute [local irreducible] quantumAdapter classicalAdapter QuantumOracleBackend.flatCompile
  QuantumOracleBackend.Primitive.flatSequence

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

variable (recover : ∀ N, Recoverer obfuscate hObfuscate evaluator ot N)

variable
  (hOT : EncodedOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : (IOFamily.standard obfuscate hObfuscate).SecureOn
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hrecover : QuantumOracleBackend.PolynomialFamily recover)
  (Ce de : Nat) (hCe : 0<Ce)
  (C d cutoff Ag kg jg : Nat) (hC : 16≤C) (hdMenu : 1≤d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam+1)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff≤lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff≤lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hPerfect hrecover hCe hC hdMenu hcomplete hsound hreduce in
/-- Conditional average planted-point hardness on the actual full KeyGen law. -/
theorem seeded_legal_average_planted_point_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenPointSuccess obfuscate hObfuscate evaluator ot recover N hlegal.1}.Finite := by
  have hsearch := quantumAdapter_polynomial (graph obfuscate hObfuscate evaluator ot)
    (graph_polynomial obfuscate hObfuscate evaluator ot) recover hrecover
  have hf := EncodedOriginalSearchInstantiatedMain.seeded_legal_average_fullKeyGen_search_indices_finite
    obfuscate hObfuscate evaluator ot (searchFamily obfuscate hObfuscate evaluator ot recover)
    hOT hsourceSecurity hPerfect hsearch Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce
  apply hf.subset
  intro N hN
  obtain ⟨hlegal,hs⟩ := hN
  exact ⟨hlegal,hs.trans (point_le_search obfuscate hObfuscate evaluator ot recover hPerfect N hlegal.1)⟩

include hOT hsourceSecurity hPerfect hrecover hCe hC hdMenu hcomplete hsound hreduce in
/-- Exact finite serialized retained-key recovery has negligible average success
in the legal-index, nonuniform quantum program model of the original T4. -/
theorem seeded_legal_average_exact_retained_key_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hlegal.1}.Finite := by
  have hf := seeded_legal_average_planted_point_indices_finite obfuscate hObfuscate evaluator ot recover
    hOT hsourceSecurity hPerfect hrecover Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce
  apply hf.subset
  intro N hN
  obtain ⟨hlegal,hs⟩ := hN
  exact ⟨hlegal,hs.trans (exact_le_point obfuscate hObfuscate evaluator ot recover N hlegal.1)⟩

end NuSeal.EncodedExactRecoveryMain

#print axioms NuSeal.EncodedExactRecoveryMain.seeded_legal_average_planted_point_indices_finite
#print axioms NuSeal.EncodedExactRecoveryMain.seeded_legal_average_exact_retained_key_indices_finite
