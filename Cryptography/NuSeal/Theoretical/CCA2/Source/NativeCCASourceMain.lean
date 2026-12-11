import Theoretical.CCA2.Source.NativeCCASourceChecked

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! End-to-end classical-ROM CCA-to-checked-source transfer for the fixed
native construction. The solver is literal complete fair-tape NAND code.
The cutoff follows from the existing primitive security assumptions; no
useful mass, response-law equality, primitive loss envelopes, or extraction
interface is an additional premise. Coordinate and sign are index-only
nonuniform advice, and the resource bound includes their actual code.
-/
namespace NuSeal.NativeCCA.SourceMain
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
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)

def solver (B exponent : Nat) (hB : 0 < B) :=
  SourceFamily.solver obfuscate hObfuscate evaluator ot source0 source1
    (SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect) B exponent hB

include hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 hOT hsourceSecurity hgcSecurity in
theorem end_to_end (B exponent : Nat) (hB : 0 < B) :
    ∃ bound : Monomial, ∃ cutoff, ∀ N (hN : 16 ≤ N),
    ClassicalOracleBackend.measuredResource
      (solver obfuscate hObfuscate evaluator ot source0 source1 hPerfect B exponent hB N hN) ≤ bound.eval N ∧
    (∀ a : SourcePaddingCircuit.originalInstance N,
      ((solver obfuscate hObfuscate evaluator ot source0 source1 hPerfect B exponent hB N hN).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => ∃ w, EncodedOriginalRecoveryComplete.readAnswer hN packet = some w ∧
          FiniteMain.verifyAnswer hN a w ≠ true) = 0) ∧
    EncodedOTSupportMenu.SolverNo hN (QuantumOracleBackend.fromClassical
      (solver obfuscate hObfuscate evaluator ot source0 source1 hPerfect B exponent hB N hN)) ∧
    (ActualRoleLegalIndex N → cutoff ≤ N →
      2*ell N*(inverseThreshold B exponent N : ℝ)+SourceCCA.loss obfuscate hObfuscate evaluator ot source0 source1 N ≤
        SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N →
      ∀ a : SourcePaddingCircuit.originalInstance N,
      (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
      2/3 < ((solver obfuscate hObfuscate evaluator ot source0 source1 hPerfect B exponent hB N hN).law
        (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true)) := by
  let coordinate := SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 hPerfect
  obtain ⟨testBound,heventual⟩ := SourceFamily.solver_eventual obfuscate hObfuscate evaluator ot source0 source1
    coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 B exponent hB
  obtain ⟨os,orr,iss,irr,gc,src,hos,hor,hiss,hirr,hgc,hsrc,hsec⟩ :=
    SourceFamily.primitive_security obfuscate hObfuscate evaluator ot source0 source1 coordinate
      hOT hsourceSecurity hgcSecurity hPerfect testBound
  obtain ⟨cutoff,hsuccess⟩ := heventual os orr iss irr gc src hos hor hiss hirr hgc hsrc
  obtain ⟨bound,hbound⟩ := SourceFamily.solver_resources obfuscate hObfuscate evaluator ot source0 source1
    coordinate hell hcontext hc0 hg0 hq0 hc1 hg1 hq1 B exponent hB
  refine ⟨bound,cutoff,fun N hN => ⟨hbound N hN,?_,?_,?_⟩⟩
  · exact fun a => SourceFamily.solver_checked obfuscate hObfuscate evaluator ot source0 source1
      coordinate B exponent hB N hN a
  · exact SourceFamily.solver_no obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN
  · intro hlegal hlarge hgap a hyes
    exact hsuccess N hN hlegal hlarge (hsec N hN hlegal)
      (SourceCCA.cpa_threshold obfuscate hObfuscate evaluator ot source0 source1 hPerfect N hN _ hgap) a hyes

end NuSeal.NativeCCA.SourceMain
