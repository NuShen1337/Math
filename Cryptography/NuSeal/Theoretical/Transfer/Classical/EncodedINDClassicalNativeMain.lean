import Theoretical.Transfer.Classical.EncodedINDClassicalNativeReduction

/-! Ordinary two-stage classical bit IND for the fully instantiated original
honest construction, conditional only on native classical iO/strong OT,
native perfect functionality and the stated external matrix Karp reductions.
The decoder construction, its resources, exact IND identity, fixed-index
inversion, full-KeyGen useful mass and the T2 contradiction are all discharged. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedINDClassicalNative.Main
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms
open EncodedINDClassical EncodedINDClassicalNative.Family

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {stateWidth : Nat → Nat}
  (A : ∀ N, Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (ciphertextWidth obfuscate hObfuscate evaluator ot N) (stateWidth N))
  (hA : Adversary.Polynomial A)
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn
    (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn
    (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)
  (C d cutoff Ag kg jg : Nat) (hC : 16≤C) (hdMenu : 1≤d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hA hOT hsourceSecurity hgcSecurity hPerfect hC hdMenu hcomplete hsound hreduce in
theorem legal_absoluteAdvantage_indices_finite (B exponent : Nat) (hB : 0<B) :
    {N | ActualRoleLegalIndex N ∧ (inverseThreshold B exponent N : ℝ) ≤
      |advantage obfuscate hObfuscate evaluator ot A N|}.Finite := by
  have hfinite := EncodedClassicalOriginalInstantiatedMain.legal_goodMass_indices_finite
    obfuscate hObfuscate evaluator ot
    (prepare obfuscate hObfuscate evaluator ot) (fresh obfuscate hObfuscate evaluator ot A)
    hOT hsourceSecurity hgcSecurity hPerfect
    (prepare_polynomial obfuscate hObfuscate evaluator ot A hA)
    (fresh_polynomial obfuscate hObfuscate evaluator ot A hA)
    (2*B) exponent B exponent (by omega) hB
    C d cutoff Ag kg jg hC hdMenu reduce hcomplete hsound hreduce
  apply hfinite.subset
  intro N hN
  exact threshold_mem_goodMass obfuscate hObfuscate evaluator ot A B exponent hB hN.1 hN.2

include hA hOT hsourceSecurity hgcSecurity hPerfect hC hdMenu hcomplete hsound hreduce in
/-- Complete conditional classical IND conclusion on the original legal
indices. No useful-mass, law-identity, wrapper-admission or target-security
premise remains. The advantage is independently defined from the ordinary
two-stage IND law under full honest KeyGen and honest encryption. -/
theorem absolute_ind_negligible_on_legal_indices :
    NegligibleOnProtectedRoles id (advantage obfuscate hObfuscate evaluator ot A) := by
  intro exponent
  obtain ⟨bound, hbound⟩ := (legal_absoluteAdvantage_indices_finite
    obfuscate hObfuscate evaluator ot A hA hOT hsourceSecurity hgcSecurity hPerfect
    C d cutoff Ag kg jg hC hdMenu reduce hcomplete hsound hreduce 1 exponent (by decide)).bddAbove
  refine ⟨bound+1, ?_⟩
  intro N hlarge hprotected
  obtain ⟨M, hlegal, hMN⟩ := hprotected
  change M=N at hMN
  subst M
  have hnot : ¬ (inverseThreshold 1 exponent N : ℝ) ≤
      |advantage obfuscate hObfuscate evaluator ot A N| := by
    intro hadv
    have hle := hbound (show N ∈ {N | ActualRoleLegalIndex N ∧
      (inverseThreshold 1 exponent N : ℝ) ≤ |advantage obfuscate hObfuscate evaluator ot A N|}
        from ⟨hlegal, hadv⟩)
    omega
  have hlt := lt_of_not_ge hnot
  have heq : (inverseThreshold 1 exponent N : ℝ) = 1/((N:ℝ)+1)^exponent := by
    simp [inverseThreshold]
  rw [heq] at hlt
  exact hlt.le

end NuSeal.EncodedINDClassicalNative.Main

#print axioms NuSeal.EncodedINDClassicalNative.Main.legal_absoluteAdvantage_indices_finite
#print axioms NuSeal.EncodedINDClassicalNative.Main.absolute_ind_negligible_on_legal_indices
