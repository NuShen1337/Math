import Theoretical.Bounds.NativeWorkSolverCost
import Theoretical.Bounds.NativeWorkAdmissions
import Theoretical.Bounds.NativeWorkScale
import Theoretical.CCA2.Source.NativeCCAGoodIndices

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section

namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources NativeWork
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

section IND
variable {stateWidth : Nat → Nat}
  (A : ∀ N, EncodedINDClassical.Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (cipherWidth obfuscate hObfuscate evaluator ot N) (stateWidth N))

local notation "P" => EncodedINDClassicalNative.Family.programs obfuscate hObfuscate evaluator ot
  (EncodedINDClassicalNative.Family.fresh obfuscate hObfuscate evaluator ot A)

def indSolver (B exponent : Nat) (hB : 0 < B) (N : Nat) (hN : 16 ≤ N) :=
  EncodedClassicalOriginalConditionalMain.solver (graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N)) P
    (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N))
    (2*B) exponent B exponent (by omega) N hN

variable {W : ℕ → ℕ} (hW : ∀ n, n ≤ W n)

include hW in
theorem schedule_ind_prices (hH : Within W (fun N => (P N).adversary.measuredResource))
    (hF : Within W (fun N => (P N).fresh.measuredResource))
    (B : ℕ → ℕ) (exponent : ℕ) (pos : ∀ n, 0 < B n) (budget : Within W B) :
    ∃ q z : Monomial,
    (∀ n, EncodedClassicalOriginalAdmissions.Admissions (graph obfuscate hObfuscate evaluator ot n)
      (ot.programs (otRole n)) (ot.correct (otRole n))
      (P n)
      (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot n) (ot.correct (otRole n))
      (Monomial.const (q.eval (W n))) (2*B n) exponent) ∧
    ∀ n (h : 16 ≤ n), (indSolver obfuscate hObfuscate evaluator ot A (B n) exponent (pos n) n h).measuredResource ≤ z.eval (W n) := by
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let io := IOFamily.standard obfuscate hObfuscate
  let prog := P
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
  obtain ⟨q,hq⟩ := all_tests_at
    (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    prog srcProg (fun N => ot.correct (otRole N)) hW hm hr hk hfg hr hst hk hcode hresponse (polynomiallyBounded_const 0)
    hfg hsender hsource hgc hH hF hresponse hdecoder exponent (fun n => 2*B n) (fun n => Nat.mul_pos (by decide) (pos n)) ((Within.const 2).mul budget)
  obtain ⟨z,hz⟩ := checked_cost_at
    (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    prog srcProg (fun N => ot.correct (otRole N)) hW hm hr hk hfg hr hst hk hcode hresponse (polynomiallyBounded_const 0)
    hfg hsender hsource hgc hH hF exponent exponent (fun n => 2*B n) B (fun n => Nat.mul_pos (by decide) (pos n)) pos ((Within.const 2).mul budget) budget
  exact ⟨q,z,hq,hz⟩

include hW in
theorem recovery_ind_prices (hH : Within W (fun N => (P N).adversary.measuredResource))
    (hF : Within W (fun N => (P N).fresh.measuredResource))
    (B exponent : ℕ) (hB : 0 < B) :
    ∃ q z : Monomial,
    (∀ N (hN : 16 ≤ N), (indSolver obfuscate hObfuscate evaluator ot A B exponent hB N hN).measuredResource ≤ z.eval (W N)) ∧
    ∀ (os orr iss irr gc src : ℕ → ℝ),
    Negligible os → Negligible orr → Negligible iss → Negligible irr → Negligible gc → Negligible src →
    ∃ cutoff, ∀ N (hN : 16 ≤ N), ActualRoleLegalIndex N → cutoff ≤ N →
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (EncodedClassicalOriginalRecoveryAdmitted.originalData
        (graph obfuscate hObfuscate evaluator ot) (fun n => ot.programs (otRole n)) P
        (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot)
        (fun n => ot.correct (otRole n)) N hN)
      (ot.image (otRole N)) (Monomial.const (q.eval (W N))) (os N) (orr N) (iss N) (irr N) (gc N) (src N) →
    (inverseThreshold B exponent N : ℝ) ≤ |EncodedINDClassicalNative.Family.advantage obfuscate hObfuscate evaluator ot A N| →
    ∀ a, (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
    2/3 < ((indSolver obfuscate hObfuscate evaluator ot A B exponent hB N hN).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  let prog := P
  let srcProg := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  have hm := graph_polynomial obfuscate hObfuscate evaluator ot
  have hr := polynomiallyBounded_comp ot.receiverTape_poly otRole_polynomial
  obtain ⟨q,z,hq,hz⟩ := schedule_ind_prices obfuscate hObfuscate evaluator ot A hW hH hF
    (fun _ => B) exponent (fun _ => hB) (Within.const B)
  have heventual := EncodedClassicalOriginalRecoveryEventual.eventual_at_admitted
    (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N)) (fun N => ot.correct (otRole N))
    prog srcProg (fun N => ot.correct (otRole N)) hm hr (2*B) exponent B exponent (by omega) hB
    (fun N => Monomial.const (q.eval (W N))) hq
  refine ⟨q,z,hz,fun os orr iss irr gc src hos horr hiss hirr hgc hsrc => ?_⟩
  obtain ⟨cutoff,hcutoff,hsuccess⟩ := heventual os orr iss irr gc src hos horr hiss hirr hgc hsrc
  refine ⟨cutoff,fun N hN hlegal hlarge hsec hadv a hyes => ?_⟩
  obtain ⟨_,hmass⟩ := EncodedINDClassicalNative.Family.threshold_mem_goodMass obfuscate hObfuscate evaluator ot A B exponent hB hlegal hadv
  have hrun := hsuccess N hlarge hsec.outerSender hsec.outerReceiver hsec.imageSender hsec.imageReceiver
    hsec.gcIO hsec.sourceIO hsec.sourceCorrect hmass a hyes
  unfold indSolver
  rw [EncodedClassicalOriginalConditionalMain.solver_law_eq]
  exact hrun

end IND

variable  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))

/-- Input and retained state widths and the complete syntax of both adaptive oracle stages. -/
def stageWork (N : ℕ) := contextWidth N + stateWidth N +
  (source0 N).program.constants + (source0 N).program.gates + (source0 N).program.calls +
  (source1 N).program.constants + (source1 N).program.gates + (source1 N).program.calls

variable {W : ℕ → ℕ} (hi : Function.Injective W) (hW : ∀ n, n ≤ W n)
  (hell : Within W ell)
  (hw : Within W (stageWork obfuscate hObfuscate evaluator ot source0 source1))

include hi hW hell hw in
theorem response_prices :
    let prog := programs obfuscate hObfuscate evaluator ot source0 source1 coordinate
    Within W (fun N => (prog N).adversary.measuredResource) ∧
    Within W (fun N => (prog N).fresh.measuredResource) := by
  let i := indexAt W
  have lift {f : ℕ → ℕ} (hf : Within W f) : PolynomiallyBounded (fun m => f (i m)) :=
    (within_iff_reindexed hi).mp hf
  have shape {f : ℕ → ℕ} (h : ∀ n, f n ≤ stageWork obfuscate hObfuscate evaluator ot source0 source1 n) :=
    lift (hw.mono h)
  have hb := lift (Within.of_poly hW (EquivalentKeyRecoveryNativeData.encryption_polynomial
    obfuscate hObfuscate evaluator ot))
  have htag := lift (Within.of_poly hW (show PolynomiallyBounded (fun n : ℕ => n) from
    ⟨⟨1,1⟩,fun n => by simp [Monomial.eval]⟩))
  have ha := ResponseINDAdapter.actual_polynomial (fun m => encryption obfuscate hObfuscate evaluator ot (i m))
    (fun m => source0 (i m)) (fun m => source1 (i m)) hb (lift hell) htag
    (shape (f := contextWidth) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source0 n).program.constants) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source0 n).program.gates) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source0 n).program.calls) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source1 n).program.constants) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source1 n).program.gates) (fun n => by dsimp [stageWork]; omega))
    (shape (f := fun n => (source1 n).program.calls) (fun n => by dsimp [stageWork]; omega))
    (fun m => coordinate (i m))
  constructor
  · apply (within_iff_reindexed hi).2
    apply EncodedINDClassical.emptyDescription_polynomial
    simpa only [Nat.add_zero] using ha.1
  · apply (within_iff_reindexed hi).2
    exact EncodedINDClassical.Adversary.orientedFresh_polynomial _ ha _

include hi hW hell hw in
theorem schedule_prices (B : ℕ → ℕ) (exponent : ℕ) (pos : ∀ n, 0 < B n) (budget : Within W B) :
    ∃ q z : Monomial,
    (∀ n, EncodedClassicalOriginalAdmissions.Admissions (graph obfuscate hObfuscate evaluator ot n)
      (ot.programs (otRole n)) (ot.correct (otRole n))
      (programs obfuscate hObfuscate evaluator ot source0 source1 coordinate n)
      (EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot n) (ot.correct (otRole n))
      (Monomial.const (q.eval (W n))) (2*B n) exponent) ∧
    ∀ n (h : 16 ≤ n), (solver obfuscate hObfuscate evaluator ot source0 source1 coordinate
      (B n) exponent (pos n) n h).measuredResource ≤ z.eval (W n) := by
  obtain ⟨hH,hF⟩ := response_prices obfuscate hObfuscate evaluator ot source0 source1 coordinate hi hW hell hw
  exact schedule_ind_prices obfuscate hObfuscate evaluator ot
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate) hW hH hF B exponent pos budget

include hi hW hell hw in
theorem recovery_prices (B exponent : ℕ) (hB : 0 < B) :
    ∃ q z : Monomial,
    (∀ N (hN : 16 ≤ N), (solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN).measuredResource ≤ z.eval (W N)) ∧
    ∀ (os orr iss irr gc src : ℕ → ℝ),
    Negligible os → Negligible orr → Negligible iss → Negligible irr → Negligible gc → Negligible src →
    ∃ cutoff, ∀ N (hN : 16 ≤ N), ActualRoleLegalIndex N → cutoff ≤ N →
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (recoveryData obfuscate hObfuscate evaluator ot source0 source1 coordinate N hN)
      (ot.image (otRole N)) (Monomial.const (q.eval (W N))) (os N) (orr N) (iss N) (irr N) (gc N) (src N) →
    (inverseThreshold B exponent N : ℝ) ≤ |advantage obfuscate hObfuscate evaluator ot source0 source1 coordinate N| →
    ∀ a, (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
    2/3 < ((solver obfuscate hObfuscate evaluator ot source0 source1 coordinate B exponent hB N hN).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalRecoveryComplete.readAnswer hN packet).isSome = true) := by
  obtain ⟨hH,hF⟩ := response_prices obfuscate hObfuscate evaluator ot source0 source1 coordinate hi hW hell hw
  exact recovery_ind_prices obfuscate hObfuscate evaluator ot
    (attack obfuscate hObfuscate evaluator ot source0 source1 coordinate) hW hH hF B exponent hB

end NuSeal.NativeCCA.SourceFamily
