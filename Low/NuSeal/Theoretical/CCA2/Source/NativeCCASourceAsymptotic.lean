import Theoretical.CCA2.Source.NativeCCASourceMain
import MathlibImports

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section

/-! Statistical losses are negligible only with a growing seed length.
The finite transfer theorem has no such restriction; a fixed seed length is
not silently promoted to an asymptotic security parameter.
-/
namespace NuSeal.NativeCCA.SourceAsymptotic
open EncodedOracleDAG FiniteRealLaw WrapperResources Filter
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

theorem negligible_inverse_two : Negligible (fun N => ((2:ℝ)^N)⁻¹) := by
  intro k
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (r := 2) (by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp h
  refine ⟨M,fun N hN => ?_⟩
  change |((2:ℝ)^N)⁻¹| ≤ 1/((N:ℝ)+1)^k
  have hb := hM (N+1) (by omega)
  simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ (N+1:Nat) by positivity),
    abs_of_pos (show (0:ℝ)<2 by norm_num)] at hb
  simp only [Nat.cast_add,Nat.cast_one,pow_succ] at hb
  have hh : ((N:ℝ)+1)^k ≤ (2:ℝ)^N := by nlinarith
  rw [abs_of_pos (by positivity),← one_div]
  exact one_div_le_one_div_of_le (by positivity) hh

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))

theorem advantage_nonneg (N : Nat) : 0 ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N := by
  by_cases hN : 16 ≤ N
  · simp only [SourceCCA.advantage,dite_eq_left hN,SourceCCA.advantageAt]
    exact SourceTransport.ccaAdvantage_nonneg _ _ _ _ _ _ _ _ _
  · simp only [SourceCCA.advantage,dite_eq_right hN,le_refl]

theorem loss_nonneg (N : Nat) : 0 ≤ SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N := by
  unfold SourceCCA.loss SourceTransport.loss
  positivity

theorem loss_negligible (hell : PolynomiallyBounded ell)
    (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
    (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))
    (hseed : ∀ N, N ≤ ell N) :
    Negligible (SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1) := by
  have hQ : PolynomiallyBounded (fun N => Frontend.publicCalls (source0 N).program+Frontend.publicCalls (source1 N).program) :=
    polynomiallyBounded_add (polynomiallyBounded_of_le hq0 (fun N => Frontend.publicCalls_le _))
      (polynomiallyBounded_of_le hq1 (fun N => Frontend.publicCalls_le _))
  have hD : PolynomiallyBounded (fun N => Frontend.decryptCalls (source0 N).program+Frontend.decryptCalls (source1 N).program) :=
    polynomiallyBounded_add (polynomiallyBounded_of_le hq0 (fun N => Frontend.decryptCalls_le _))
      (polynomiallyBounded_of_le hq1 (fun N => Frontend.decryptCalls_le _))
  have hSeed := negligible_role_transfer negligible_inverse_two ell 0 (fun N _ => hseed N)
  have hguess := AsymptoticBudgets.negligible_mul_polynomiallyBounded hSeed hQ
  have herror := AsymptoticBudgets.negligible_mul_polynomiallyBounded negligible_inverse_two
    (polynomiallyBounded_mul (polynomiallyBounded_add hQ (polynomiallyBounded_const 1)) hell)
  have htag := AsymptoticBudgets.negligible_mul_polynomiallyBounded negligible_inverse_two hD
  change Negligible (fun N => SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N)
  simpa only [SourceCCA.loss,SourceTransport.loss,Nat.cast_mul,div_eq_mul_inv] using
    negligible_add (negligible_add hguess herror) htag

end NuSeal.NativeCCA.SourceAsymptotic
