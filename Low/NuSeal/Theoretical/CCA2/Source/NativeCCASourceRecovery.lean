import Theoretical.CCA2.Source.NativeCCASourceCCA

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! The actual source program succeeds from the actual response's IND
advantage. The useful-key mass is derived; only the original primitive
comparisons remain in this intermediate negligible-loss theorem.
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

def recoveryData (N : Nat) (hN : 16 ≤ N) :=
  EncodedClassicalOriginalRecoveryAdmitted.originalData (graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N)) (programs obfuscate hObfuscate evaluator ot source0 source1 coordinate)
    (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot)
    (fun N => ot.correct (otRole N)) N hN

variable
  (hell : PolynomiallyBounded ell) (hcontext : PolynomiallyBounded contextWidth)
  (hc0 : PolynomiallyBounded (fun N => (source0 N).program.constants))
  (hg0 : PolynomiallyBounded (fun N => (source0 N).program.gates))
  (hq0 : PolynomiallyBounded (fun N => (source0 N).program.calls))
  (hc1 : PolynomiallyBounded (fun N => (source1 N).program.constants))
  (hg1 : PolynomiallyBounded (fun N => (source1 N).program.gates))
  (hq1 : PolynomiallyBounded (fun N => (source1 N).program.calls))

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 in
theorem solver_eventual (B exponent : Nat) (hB : 0 < B) :
    ∃ bound : Monomial,
    ∀ (os orr iss irr gc src : Nat → ℝ),
    Negligible os → Negligible orr → Negligible iss → Negligible irr → Negligible gc → Negligible src →
    ∃ cutoff, ∀ N (hN : 16 ≤ N), ActualRoleLegalIndex N → cutoff ≤ N →
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (recoveryData obfuscate hObfuscate evaluator ot source0 source1 coordinate N hN)
      (ot.image (otRole N)) bound (os N) (orr N) (iss N) (irr N) (gc N) (src N) →
    (inverseThreshold B exponent N : ℝ) ≤ |advantage obfuscate hObfuscate evaluator ot source0 source1 coordinate N| →
    ∀ a : SourcePaddingCircuit.originalInstance N,
    (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
    2/3 < ((solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let io := IOFamily.standard obfuscate hObfuscate
  let prog := programs obfuscate hObfuscate evaluator ot source0 source1 coordinate
  let srcProg := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  have hm := graph_polynomial obfuscate hObfuscate evaluator ot
  have hr := polynomiallyBounded_comp ot.receiverTape_poly otRole_polynomial
  have hk := polynomiallyBounded_comp ot.keyWidth_poly otRole_polynomial
  have hfg := polynomiallyBounded_comp ot.firstGates_poly otRole_polynomial
  have hst := polynomiallyBounded_comp ot.senderTape_poly otRole_polynomial
  have hresponse := polynomiallyBounded_comp ot.responseWidth_poly otRole_polynomial
  have hcode := polynomiallyBounded_comp io.nativeCodeWidth_poly cfg.gcPolynomial
  have hsender := polynomiallyBounded_comp ot.senderGates_poly otRole_polynomial
  have hdecoder := polynomiallyBounded_comp ot.decoderGates_poly otRole_polynomial
  have hsource : ClassicalOracleBackend.PolynomialFamily srcProg :=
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
  obtain ⟨bound,heventual⟩ := EncodedClassicalOriginalRecoveryEventual.actual_program_eventually_returns_checked_answer
    (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    prog srcProg (fun N => ot.correct (otRole N)) hm hr hk hfg hr hst hk hcode hresponse (polynomiallyBounded_const 0)
    hfg hsender hsource hgc hH hF hresponse hdecoder (2*B) exponent B exponent (by omega) hB
  refine ⟨bound,fun os orr iss irr gc src hos horr hiss hirr hgc hsrc => ?_⟩
  obtain ⟨cutoff,hcutoff,hsuccess⟩ := heventual os orr iss irr gc src hos horr hiss hirr hgc hsrc
  refine ⟨cutoff,fun N hN hlegal hlarge hsec hadv a hyes => ?_⟩
  obtain ⟨_,hmass⟩ := threshold_goodMass obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB hlegal hadv
  have hrun := hsuccess N hlarge hsec.outerSender hsec.outerReceiver hsec.imageSender hsec.imageReceiver
    hsec.gcIO hsec.sourceIO hsec.sourceCorrect hmass a hyes
  unfold solver
  rw [EncodedClassicalOriginalConditionalMain.solver_law_eq]
  exact hrun

end NuSeal.NativeCCA.SourceFamily
