import Theoretical.CCA2.Games.NativeCCAResponseINDAdapter
import Theoretical.Recovery.EquivalentKeyRecoveryNativeResources
import Theoretical.Transfer.Classical.EncodedINDClassicalNativeReduction
import Theoretical.Transfer.Classical.EncodedClassicalOriginalConditionalData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Instantiate the actual CCA response at the fixed honest native NuSeal
configuration and install it in the original checked source-recovery program.
All source/GC/OT role choices and honest programs precede the adversary.
-/
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

abbrev publicWidth := EquivalentKeyRecoveryNativeData.publicWidth obfuscate hObfuscate evaluator ot
abbrev cipherWidth := EquivalentKeyRecoveryNativeData.ciphertextWidth obfuscate hObfuscate evaluator ot
abbrev encryption := EquivalentKeyRecoveryNativeData.encryption obfuscate hObfuscate evaluator ot

variable {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))

def response (N : Nat) : ClassicalOracleBackend.Primitive
    (publicWidth obfuscate hObfuscate evaluator ot N+cipherWidth obfuscate hObfuscate evaluator ot N) 1 :=
  ResponseCircuit.primitive (encryption obfuscate hObfuscate evaluator ot N) (source0 N) (source1 N) (coordinate N)

def attack (N : Nat) : EncodedINDClassical.Adversary (publicWidth obfuscate hObfuscate evaluator ot N)
    (cipherWidth obfuscate hObfuscate evaluator ot N) 0 :=
  ResponseINDAdapter.adversary (response obfuscate hObfuscate evaluator ot source0 source1 coordinate N)

def advantage := EncodedINDClassicalNative.Family.advantage obfuscate hObfuscate evaluator ot
  (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate)

def fresh := EncodedINDClassicalNative.Family.fresh obfuscate hObfuscate evaluator ot
  (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate)

def programs := EncodedINDClassicalNative.Family.programs obfuscate hObfuscate evaluator ot
  (fresh obfuscate hObfuscate evaluator ot source0 source1 coordinate)

def solver (B exponent : Nat) (hB : 0 < B) (N : Nat) (hN : 16 ≤ N) :=
  EncodedClassicalOriginalConditionalMain.solver (graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    (programs obfuscate hObfuscate evaluator ot source0 source1 coordinate)
    (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N))
    (2*B) exponent B exponent (by omega) N hN

theorem solver_no (B exponent : Nat) (hB : 0 < B) (N : Nat) (hN : 16 ≤ N) :
    EncodedOTSupportMenu.SolverNo hN (QuantumOracleBackend.fromClassical
      (solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN)) := by
  exact EncodedClassicalOriginalConditionalMain.solver_no (graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    (programs obfuscate hObfuscate evaluator ot source0 source1 coordinate)
    (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N))
    (2*B) exponent B exponent (by omega) N hN

theorem threshold_goodMass (B exponent : Nat) (hB : 0 < B) {N : Nat} (hlegal : ActualRoleLegalIndex N)
    (hadv : (inverseThreshold B exponent N : ℝ) ≤ |advantage obfuscate hObfuscate evaluator ot source0 source1 coordinate N|) :
    N ∈ EncodedClassicalOriginalInstantiatedMain.goodMassIndices obfuscate hObfuscate evaluator ot
      (EncodedINDClassicalNative.Family.prepare obfuscate hObfuscate evaluator ot)
      (fresh obfuscate hObfuscate evaluator ot source0 source1 coordinate) (2*B) exponent B exponent := by
  exact EncodedINDClassicalNative.Family.threshold_mem_goodMass obfuscate hObfuscate evaluator ot
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate) B exponent hB hlegal hadv

variable (hell : PolynomiallyBounded ell) (hcontext : PolynomiallyBounded contextWidth)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 in
theorem response_polynomial : ClassicalOracleBackend.PolynomialFamily
    (response obfuscate hObfuscate evaluator ot source0 source1 coordinate) := by
  have htag : PolynomiallyBounded (fun N : Nat => N) := by
    refine ⟨⟨1,1⟩,fun N => ?_⟩
    simp [Monomial.eval]
  exact ResponseResources.polynomial_family (encryption obfuscate hObfuscate evaluator ot) source0 source1
    (EquivalentKeyRecoveryNativeData.encryption_polynomial obfuscate hObfuscate evaluator ot)
    hell htag hcontext hc0 hg0 hq0 hc1 hg1 hq1 coordinate

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 in
theorem attack_polynomial : EncodedINDClassical.Adversary.Polynomial
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate) := by
  exact ResponseINDAdapter.polynomial _
    (response_polynomial obfuscate hObfuscate evaluator ot source0 source1 coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1)

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 in
theorem fresh_polynomial : ClassicalOracleBackend.PolynomialFamily
    (fresh obfuscate hObfuscate evaluator ot source0 source1 coordinate) := by
  exact EncodedINDClassicalNative.Family.fresh_polynomial obfuscate hObfuscate evaluator ot
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate)
    (attack_polynomial obfuscate hObfuscate evaluator ot source0 source1 coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1)

end NuSeal.NativeCCA.SourceFamily
