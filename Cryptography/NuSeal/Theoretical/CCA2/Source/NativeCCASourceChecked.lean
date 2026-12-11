import Theoretical.CCA2.Source.NativeCCASourceSecurity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! A checked-answer guarantee for every source instance, including those
outside the promise. No primitive security assumption is used for soundness.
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
  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))

theorem solver_checked (B exponent : Nat) (hB : 0 < B) (N : Nat) (hN : 16 ≤ N)
    (a : SourcePaddingCircuit.originalInstance N) :
    ((solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).prob
      (fun packet => ∃ w, EncodedOriginalRecoveryComplete.readAnswer hN packet = some w ∧
        FiniteMain.verifyAnswer hN a w ≠ true) = 0 := by
  unfold solver
  rw [EncodedClassicalOriginalConditionalMain.solver_law_eq]
  let data := recoveryData obfuscate hObfuscate evaluator ot source0 source1 coordinate N hN
  refine (EncodedOriginalRecoveryComplete.compile_returned_law hN data.graph data.programs data.source data.correct
    (ot.image (otRole N)) (inverseThreshold (2*B) exponent N) (inverseThreshold_pos _ _ _ (by omega))
    (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold B exponent N)) a
    (fun out => ∃ w, out = some w ∧ FiniteMain.verifyAnswer hN a w ≠ true)).trans ?_
  have hnever : ∀ trials : Fin (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
      (inverseThreshold B exponent N)) → EncodedOriginalRecoveryTrials.Trial
        (keyWidth := ot.keyWidth (otRole N)) hN data.graph,
      ¬ ∃ w, FinalSourceMatrixTM2.returnedOriginal hN data.graph a trials = some w ∧
        FiniteMain.verifyAnswer hN a w ≠ true := by
    intro trials ⟨w,hw,hbad⟩
    exact hbad (FinalSourceMatrixTM2.returnedOriginal_sound hN data.graph a trials w hw)
  simp only [hnever]
  simp [FiniteRealLaw.prob,FiniteRealLaw.expect,FiniteRealLaw.indicator]

end NuSeal.NativeCCA.SourceFamily
