import Theoretical.CCA2.Source.NativeCCASourceFamily

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! The checked source solver containing the actual CCA response has a
complete physical polynomial envelope. Honest source/GC/OT resources come
from the fixed native configuration; no solver-budget premise is supplied.
-/
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))
  (hell : PolynomiallyBounded ell) (hcontext : PolynomiallyBounded contextWidth)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 in
theorem solver_resources (B exponent : Nat) (hB : 0 < B) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      ClassicalOracleBackend.measuredResource
        (solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN) ≤ bound.eval N := by
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let io := IOFamily.standard obfuscate hObfuscate
  let prog := programs obfuscate hObfuscate evaluator ot source0 source1 coordinate
  let src := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  have hm := graph_polynomial obfuscate hObfuscate evaluator ot
  have hr := polynomiallyBounded_comp ot.receiverTape_poly otRole_polynomial
  have hk := polynomiallyBounded_comp ot.keyWidth_poly otRole_polynomial
  have hfg := polynomiallyBounded_comp ot.firstGates_poly otRole_polynomial
  have hst := polynomiallyBounded_comp ot.senderTape_poly otRole_polynomial
  have hresponse := polynomiallyBounded_comp ot.responseWidth_poly otRole_polynomial
  have hcode := polynomiallyBounded_comp io.nativeCodeWidth_poly cfg.gcPolynomial
  have hsender := polynomiallyBounded_comp ot.senderGates_poly otRole_polynomial
  have hsource : ClassicalOracleBackend.PolynomialFamily src :=
    io.sourceProgram_polynomialFamily cfg.sourceRole cfg.sourcePolynomial SourceProgramSerialization.sourceFamilySeed
      cfg.sourceInputFits cfg.sourceGateFits
  have hgc : ClassicalOracleBackend.PolynomialFamily (fun N => (prog N).gcIO) :=
    io.gcProgram_polynomialFamily cfg.gcRole cfg.gcPolynomial
      (fun N => EncodedSourceIOPins.originalGCSeed (graph obfuscate hObfuscate evaluator ot N) N
        (payloadWidth (graph obfuscate hObfuscate evaluator ot N) N) (ot.receiverTape (otRole N))) cfg.gcInputFits cfg.gcGateFits
  have hH : ClassicalOracleBackend.PolynomialFamily (fun N => (prog N).adversary) :=
    EncodedINDClassicalNative.Family.prepare_polynomial obfuscate hObfuscate evaluator ot
      (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate)
      (attack_polynomial obfuscate hObfuscate evaluator ot source0 source1 coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1)
  have hF : ClassicalOracleBackend.PolynomialFamily (fun N => (prog N).fresh) :=
    fresh_polynomial obfuscate hObfuscate evaluator ot source0 source1 coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1
  exact EncodedClassicalOriginalRecoveryEventualResources.original_complete_polynomial_envelope
    (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    prog src (fun N => ot.correct (otRole N)) (2*B) exponent B exponent (by omega) hB
    hm hr hk hfg hr hst hk hcode hresponse (polynomiallyBounded_const 0) hfg hsender hsource hgc hH hF

end NuSeal.NativeCCA.SourceFamily
