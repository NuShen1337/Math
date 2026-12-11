import Theoretical.CCA2.Source.NativeCCASourceAsymptotic
import Theoretical.Transfer.Classical.ConstructedClassicalIND

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Classical-ROM CCA2 security on the original legal indices. The source maps and
their whole-menu resource bounds are derived by the existing checked
construction. It does not assert QROM or standard-model security.
-/
namespace NuSeal.NativeCCA.SourceCCA2
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {ell contextWidth stateWidth : Nat → Nat} [∀ N, NeZero (ell N)]
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (hell : PolynomiallyBounded ell) (hcontext : PolynomiallyBounded contextWidth)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))
  (hseed : ∀ N, N ≤ ell N)
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 hseed hOT hsourceSecurity hgcSecurity hPerfect in
theorem negligible_on_legal_indices :
    NegligibleOnProtectedRoles id (SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1) := by
  let coordinate := SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect
  let A := SourceFamily.attack obfuscate hObfuscate evaluator ot source0 source1 coordinate
  let cpa := SourceFamily.advantage obfuscate hObfuscate evaluator ot source0 source1 coordinate
  have hA := SourceFamily.attack_polynomial obfuscate hObfuscate evaluator ot source0 source1 coordinate
    hell hcontext hc0 hg0 hq0 hc1 hg1 hq1
  have hcpa : NegligibleOnProtectedRoles id cpa :=
    EncodedINDClassicalNative.Main.constructed_absolute_ind_negligible_on_legal_indices obfuscate hObfuscate evaluator ot A hA
      hOT hsourceSecurity hgcSecurity hPerfect
  have hz := ProtectedRoleEnvelopes.negligible_originalRoleGap id cpa hcpa 0 (fun _ _ _ => le_rfl)
  have habs : Negligible (fun N => |ProtectedRoleEnvelopes.originalRoleGap id cpa N|) := by
    intro k
    obtain ⟨M,hM⟩ := hz k
    exact ⟨M,fun N hN => by simpa only [abs_abs] using hM N hN⟩
  have hscaled := AsymptoticBudgets.negligible_mul_polynomiallyBounded habs
    (polynomiallyBounded_mul (polynomiallyBounded_const 2) hell)
  have hloss := SourceAsymptotic.loss_negligible obfuscate hObfuscate evaluator ot source0 source1 hell hq0 hq1 hseed
  have hsum := negligible_add hscaled hloss
  intro k
  obtain ⟨M,hM⟩ := hsum k
  refine ⟨M,fun N hlarge hprotected => ?_⟩
  obtain ⟨n,hlegal,hn⟩ := hprotected
  change n=N at hn
  subst n
  rw [abs_of_nonneg (SourceAsymptotic.advantage_nonneg obfuscate hObfuscate evaluator ot source0 source1 N)]
  have hb := (le_abs_self _).trans (hM N hlarge)
  have hbound : 2*(ell N : ℝ)*|cpa N|+SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N ≤
      1/((N:ℝ)+1)^k := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,ProtectedRoleEnvelopes.originalRoleGap_eq id cpa hlegal,id_eq] using hb
  exact (SourceCCA.cca_to_cpa obfuscate hObfuscate evaluator ot source0 source1 hPerfect N hlegal.1).trans hbound

end NuSeal.NativeCCA.SourceCCA2
