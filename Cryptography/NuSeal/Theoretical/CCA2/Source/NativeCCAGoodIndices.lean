import Theoretical.CCA2.Source.NativeCCASourceAsymptotic

/-! Quantitative transfer on the very indices where native CCA2 has an advantage.
The seed length is N on the legal domain and positive at the unused index zero. -/
noncomputable section
namespace NuSeal.NativeCCA.GoodIndices
open EncodedOracleDAG WrapperResources EncodedOriginalNativeRoles
open EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

local instance (N : Nat) : NeZero (max 1 N) := ⟨by omega⟩

private theorem seed_poly : PolynomiallyBounded (fun N : Nat => max 1 N) :=
  ⟨⟨1, 1⟩, fun N => by simp [Monomial.eval]⟩

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))

include hq0 hq1 in
private theorem threshold_budget (b d : Nat) (hb : 0 < b) :
    ∃ cutoff, ∀ N, cutoff ≤ N → 16 ≤ N →
      2 * (max 1 N : Nat) * (inverseThreshold (4*b) (d+1) N : ℝ) +
        SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N ≤ inverseThreshold b d N := by
  have hloss := SourceAsymptotic.loss_negligible obfuscate hObfuscate evaluator ot source0 source1
    seed_poly hq0 hq1 (fun N => le_max_right 1 N)
  obtain ⟨cutoff, hsmall⟩ := AsymptoticBudgets.eventually_le_inverse hloss (2*b) d (by omega)
  refine ⟨cutoff, fun N hlarge hN => ?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hscale : 2 * (N : ℝ) * (inverseThreshold (4*b) (d+1) N : ℝ) ≤
      (inverseThreshold b d N : ℝ) / 2 := calc
    _ ≤ 2 * ((N : ℝ)+1) * (inverseThreshold (4*b) (d+1) N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast
        (inverseThreshold_pos (4*b) (d+1) N (by omega)).le)
    _ = _ := by
      unfold inverseThreshold
      push_cast
      rw [pow_succ]
      field_simp
      ring
  have hhalf := hsmall N hlarge
  rw [max_eq_right (by omega : 1 ≤ N)]
  refine (add_le_add hscale hhalf).trans_eq ?_
  unfold inverseThreshold
  push_cast
  ring

include hq0 hq1 in
/-- A property of the actual CCA2 and bit games before invoking iO or OT privacy. -/
theorem bit_advantage (hPerfect : evaluator.Perfect) (b d : Nat) (hb : 0 < b) :
    ∃ cutoff, ∀ N, cutoff ≤ N → 16 ≤ N →
      (inverseThreshold b d N : ℝ) ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N →
      (inverseThreshold (4*b) (d+1) N : ℝ) ≤ |SourceFamily.advantage obfuscate hObfuscate evaluator ot
        source0 source1 (SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect) N| := by
  obtain ⟨cutoff, h⟩ := threshold_budget obfuscate hObfuscate evaluator ot source0 source1 hq0 hq1 b d hb
  exact ⟨cutoff, fun N hn hN hgap => SourceCCA.cpa_threshold obfuscate hObfuscate evaluator ot
    source0 source1 hPerfect N hN _ ((h N hn hN).trans hgap)⟩

variable (hcontext : PolynomiallyBounded contextWidth)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsource : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgc : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)

include hq0 hq1 hcontext hc0 hg0 hc1 hg1 hOT hsource hgc in
/-- The same polynomial solver checks every answer on every input. Its YES guarantee
uses only the CCA2 advantage threshold at the given legal index. -/
theorem checked_source (hPerfect : evaluator.Perfect) (b d : Nat) (hb : 0 < b) :
    let solve := SourceMain.solver obfuscate hObfuscate evaluator ot source0 source1 hPerfect
      (4*b) (d+1) (by omega)
    ∃ bound : Monomial, ∃ cutoff, ∀ N (hN : 16 ≤ N),
      ClassicalOracleBackend.measuredResource (solve N hN) ≤ bound.eval N ∧
      (∀ a, ((solve N hN).law (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => ∃ w, EncodedOriginalRecoveryComplete.readAnswer hN packet = some w ∧
          FiniteMain.verifyAnswer hN a w ≠ true) = 0) ∧
      EncodedOTSupportMenu.SolverNo hN (QuantumOracleBackend.fromClassical (solve N hN)) ∧
      (ActualRoleLegalIndex N → cutoff ≤ N →
        (inverseThreshold b d N : ℝ) ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N →
        ∀ a, (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
        2/3 < ((solve N hN).law (EncodedOriginalRecoveryTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true)) := by
  dsimp only
  obtain ⟨n₀, budget⟩ := threshold_budget obfuscate hObfuscate evaluator ot source0 source1 hq0 hq1 b d hb
  obtain ⟨bound, n₁, h⟩ := SourceMain.end_to_end obfuscate hObfuscate evaluator ot source0 source1
    seed_poly hcontext hc0 hg0 hq0 hc1 hg1 hq1 hOT hsource hgc hPerfect (4*b) (d+1) (by omega)
  refine ⟨bound, max n₀ n₁, fun N hN => ?_⟩
  obtain ⟨cost, checked, no, yes⟩ := h N hN
  exact ⟨cost, checked, no, fun legal hn gap => yes legal (le_trans (le_max_right _ _) hn)
    ((budget N (le_trans (le_max_left _ _) hn) hN).trans gap)⟩

end NuSeal.NativeCCA.GoodIndices

#print axioms NuSeal.NativeCCA.GoodIndices.bit_advantage
#print axioms NuSeal.NativeCCA.GoodIndices.checked_source
