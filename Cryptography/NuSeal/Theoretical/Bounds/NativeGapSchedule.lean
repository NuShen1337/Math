import Theoretical.Bounds.NativeWorkBudget

/-! Resource bounds for the original extraction schedule with a varying reciprocal
advantage. All budgets are for the very same NAND circuits and verifier. -/
noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources NandMachineFamilyResources EncodedOriginalPayload
open EncodedOriginalRecoveryResources
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem Within.const {W : ℕ → ℕ} (c : ℕ) : Within W (fun _ => c) :=
  ⟨Monomial.const c,fun _ => by simp⟩

theorem within_samples {W : ℕ → ℕ} (hW : ∀ n, n ≤ W n)
    {P L C : ℕ → ℕ} (hp : PolynomiallyBounded P) (hl : PolynomiallyBounded L)
    (d : ℕ) (pos : ∀ n, 0 < C n) (hc : Within W C) :
    Within W (fun n => sampleCount n (P n) (L n) (inverseThreshold (C n) d n)) := by
  have hbase := CountVerifierTM2Generated.sampleCount_polynomiallyBounded P L 1 d (by decide) hp hl
  apply ((hc.mul hc).mul (Within.of_poly hW hbase)).mono
  intro n
  rw [sampleCount_inverseThreshold _ _ _ _ _ (pos n), sampleCount_inverseThreshold _ _ _ 1 d (by decide)]
  exact le_of_eq (by ring)

theorem within_repetitions {W : ℕ → ℕ} (hW : ∀ n, n ≤ W n)
    {L C : ℕ → ℕ} (hl : PolynomiallyBounded L) (d : ℕ)
    (pos : ∀ n, 0 < C n) (hc : Within W C) :
    Within W (fun n => FiniteMain.Algorithms.repetitionCount (L n) (inverseThreshold (C n) d n)) := by
  have hbase := repetitionCount_polynomiallyBounded L 1 d (by decide) hl
  apply (hc.mul (Within.of_poly hW hbase)).mono
  intro n
  rw [repetitionCount_inverseThreshold _ _ _ _ (pos n), repetitionCount_inverseThreshold _ _ 1 d (by decide)]
  exact le_of_eq (by ring)

section Controller
variable {s a m r k fg keyWidth codeWidth responseWidth dWidth W : ℕ → ℕ}
  (g : ∀ n, Compiler.EvaluatorGraph (s n) (a n) (m n))
  {ST V : ℕ → Type*} (image : ∀ n, CircuitOT (r n) (k n) (fg n) (ST n) (V n))
  (hW : ∀ n, n ≤ W n) (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg) (hkey : PolynomiallyBounded keyWidth)
  (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (C : ℕ → ℕ) (d : ℕ) (pos : ∀ n, 0 < C n) (hc : Within W C)

local notation "Payload" => fun n => EncodedCommonOracle.Original.Resources.payloadLength (g n) n
local notation "Test" => fun n => EncodedOriginalControllerResources.circuit (keyWidth := keyWidth n)
  (codeWidth := codeWidth n) (responseWidth := responseWidth n) (dWidth := dWidth n)
  (g n) n (image n) (C n) d (pos n)

include hW hm hr hk hfg hkey hcode hresponse hd hc in
theorem controller_budget :
    Within W (fun n => (Test n).program.constants) ∧ Within W (fun n => (Test n).program.gates) ∧
    Within W (fun n => (Test n).program.calls) := by
  let count := fun n => CountVerifierTM2Generated.samples s a m Payload g (C n) d n
  have positive := fun n => CountVerifierTM2Generated.samples_pos s a m Payload g (C n) d (pos n) n
  have hp := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hn : Within W count := within_samples hW hp hL d pos hc
  let prep := fun n => EncodedOriginalPublicPreprocessing.circuit (g n) n (Payload n) (keyWidth n) (dWidth n)
  let verify := fun n => EncodedOriginalPublicTest.circuit (g n) n (Payload n) (keyWidth n) (count n) (positive n)
  have hprep := Within.of_poly hW (EncodedOriginalPublicPreprocessing.gates_polynomiallyBounded s a m Payload keyWidth dWidth g hm)
  have single := Within.of_poly hW (EncodedOriginalPublicTest.gates_polynomiallyBounded s a m Payload keyWidth (fun _ => 1)
    g hm hp (polynomiallyBounded_const 1) (fun _ => by decide))
  have hsucc := hn.add (Within.const 1)
  have hcount := (Within.const 3).add ((Within.of_poly hW hL).mul
    ((((Within.const 114).mul hn).mul hsucc).add ((Within.const 156).mul hsucc) |>.add (Within.const 1)))
  have hver : Within W (fun n => (verify n).gates) := (single.add hcount).mono fun n => by
    dsimp only [verify]
    rw [EncodedOriginalPublicTest.circuit_gates, EncodedOriginalPublicTest.circuit_gates,
      CountVerifierCircuit.circuit_gates, CountVerifierCircuit.circuit_gates]
    change _ + (CountExtractorCircuit.gateBudget _ (count n) + 3 + _) ≤ _ + CountExtractorCircuit.gateBudget _ (count n)
    have he : CountVerifierCircuit.witnessLength (CompiledPublicStatement.fixedLayout (g n) n) =
        CompiledPublicData.length (g n) n := CompiledPublicStatement.witnessLength_eq _ _
    rw [he]
    omega
  obtain ⟨q,hq⟩ := EncodedCommonOracle.Original.Resources.query_family_envelope s a m r k fg keyWidth codeWidth responseWidth dWidth
    g hm hr hk hfg hkey hcode hresponse hd image
  let budget := fun n => (ConcreteKEExtraction.L (g n) n+2)*count n*q.eval n
  have hb : Within W budget := (((Within.of_poly hW hL).add (Within.const 2)).mul hn).mul
    (Within.of_poly hW ⟨q,fun n => Nat.le_refl _⟩)
  have bound (n : ℕ) := EncodedExtractionController.Resources.onceTest_resources_le (prep n)
    (fun row : Fin (ConcreteKEExtraction.L (g n) n+2) =>
      EncodedCommonOracle.Original.queryCircuit (keyWidth := keyWidth n) (codeWidth := codeWidth n)
        (responseWidth := responseWidth n) (g n) n (Nat.clog 2 (Payload n)) (dWidth n) (image n) (indexedKEQuery row))
    (count n) (verify n) (q.eval n) (fun row => hq n (indexedKEQuery row))
  exact ⟨((Within.const 1).add hb).mono (fun n => (bound n).1),
    ((hprep.add hb).add hver).mono (fun n => (bound n).2.1),
    ((Within.const 1).add hb).mono (fun n => (bound n).2.2.1)⟩

include hW hm hr hk hfg hkey hcode hresponse hd hc in
theorem syntax_budget :
    Within W (fun n => syntaxBudgetAt (keyWidth := keyWidth n) (codeWidth := codeWidth n)
      (responseWidth := responseWidth n) (dWidth := dWidth n) (g n) n (image n)
      (inverseThreshold (C n) d n) (inverseThreshold_pos _ _ _ (pos n)) (familySourceGates n)) := by
  obtain ⟨tc,tg,tq⟩ := controller_budget g image hW hm hr hk hfg hkey hcode hresponse hd C d pos hc
  let count := fun n => CountVerifierTM2Generated.samples s a m Payload g (C n) d n
  let pos' := fun n => CountVerifierTM2Generated.samples_pos s a m Payload g (C n) d (pos n) n
  let E := fun n => EncodedOriginalRecoveryWitness.circuit (keyWidth := keyWidth n) (codeWidth := codeWidth n)
    (responseWidth := responseWidth n) (dWidth := dWidth n) (g n) n (image n) (count n) (pos' n)
  have he n := witness_resources_le (keyWidth := keyWidth n) (codeWidth := codeWidth n)
    (responseWidth := responseWidth n) (dWidth := dWidth n) (g n) n (image n) (count n) (pos' n)
  have ec : Within W (fun n => (E n).program.constants) := tc.mono fun n => (he n).1.le
  have eg : Within W (fun n => (E n).program.gates) := tg.mono fun n => (he n).2.1
  have eqc : Within W (fun n => (E n).program.calls) := tq.mono fun n => (he n).2.2.1.le
  let rc := Within.of_poly hW (EncodedSourceIORegeneration.constants_polynomiallyBounded s a m keyWidth g hm)
  let rg := Within.of_poly hW (EncodedSourceIORegeneration.gates_polynomiallyBounded s a m keyWidth g hm)
  let rq := Within.of_poly hW (EncodedSourceIORegeneration.calls_polynomiallyBounded s a m keyWidth g hm)
  simpa only [syntaxBudgetAt, EncodedOriginalRecoveryWitness.rebuildCircuit, ConcreteKEExtraction.L,
    EncodedSourceIORegeneration.sourceTest_constants, EncodedSourceIORegeneration.sourceTest_gates,
    EncodedSourceIORegeneration.sourceTest_calls, Circuit.keepInput, E, count,
    CountVerifierTM2Generated.samples, sampleCount, EncodedCommonOracle.Original.Resources.payloadLength,
    EncodedSourceIORegeneration.circuit_constants, EncodedSourceIORegeneration.circuit_gates,
    EncodedSourceIORegeneration.circuit_calls] using
    (((Within.const 2).add (rc.add ec)).add ((Within.of_poly hW familySourceGates_polynomiallyBounded).add (rg.add eg))).add
      ((Within.const 2).add (rq.add eqc))
end Controller

theorem checker_budget {s a m W R : ℕ → ℕ} (g : ∀ n, Compiler.EvaluatorGraph (s n) (a n) (m n))
    (hW : ∀ n, n ≤ W n) (hm : PolynomiallyBounded m) (hR : Within W R) :
    Within W (fun n => 3+FinalSourceMatrixTM2.batchGateBound (CompilerSignedPayload.compiledInputLength (g n) n)
      (n^2) 256 (n^2) (SourceProgramSerialization.sourceFamilyRadius n) (R n)) := by
  have single := Within.of_poly hW (EncodedClassicalOriginalRecoveryEventualResources.checkedGates_polynomiallyBounded
    g hm (fun _ => 1) (polynomiallyBounded_const 1))
  apply ((hR.add (Within.const 1)).mul single).mono
  intro n
  dsimp only [FinalSourceMatrixTM2.batchGateBound]
  generalize FinalSourceMatrixTM2.gateBound _ _ _ _ _ = x
  generalize SourceEncoding.bitLength _ _ _ = y
  nlinarith

end NuSeal.NativeWork
