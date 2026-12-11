import Theoretical.Recovery.EncodedOriginalRecoveryWitness
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumProgramsResourcesSource

/-! The witness-producing controller executes the same H and sample table as
original T. Its final count circuit is a subgraph of T's final verifier, so all
source resources follow from the already derived original-T envelope. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

/-- Removing final verification preserves every oracle and constant site. -/
theorem extraction_resources_le_publicTest {σ : Signature} {input desc context length : Nat}
    (H : Circuit σ input desc) (prepare : NandArithmetic.Circuit (input+desc) context)
    (queries : Fin (length+2) → Circuit σ context 1) (n : Nat) (hn : 0<n)
    (verify : NandArithmetic.Circuit (input+(length+2)*n) 1)
    (hv : (CountExtractorCircuit.circuit length n hn).gates ≤ verify.gates) :
    let E := EncodedExtractionController.extraction H prepare queries n hn
    let T := EncodedExtractionController.publicTest H prepare queries n verify
    E.program.constants = T.program.constants ∧ E.program.gates ≤ T.program.gates ∧
      E.program.calls = T.program.calls ∧ E.program.oracleWires = T.program.oracleWires ∧
      E.wires ≤ T.wires := by
  dsimp only
  have hc : (EncodedExtractionController.extraction H prepare queries n hn).program.constants =
      (EncodedExtractionController.publicTest H prepare queries n verify).program.constants := by
    simp [EncodedExtractionController.extraction, EncodedExtractionController.countRun,
      EncodedExtractionController.publicTest, Circuit.keepInput, Circuit.ofNand]
  have hg : (EncodedExtractionController.extraction H prepare queries n hn).program.gates ≤
      (EncodedExtractionController.publicTest H prepare queries n verify).program.gates := by
    simpa [EncodedExtractionController.extraction, EncodedExtractionController.countRun,
      EncodedExtractionController.publicTest, Circuit.keepInput, Circuit.ofNand,
      NandArithmetic.Circuit.gates, Nat.add_assoc] using Nat.add_le_add_left hv
        (H.program.gates+prepare.gates+(EncodedExtractionController.sampleTable queries n).program.gates)
  have hcall : (EncodedExtractionController.extraction H prepare queries n hn).program.calls =
      (EncodedExtractionController.publicTest H prepare queries n verify).program.calls := by
    simp [EncodedExtractionController.extraction, EncodedExtractionController.countRun,
      EncodedExtractionController.publicTest, Circuit.keepInput, Circuit.ofNand]
  have ho : (EncodedExtractionController.extraction H prepare queries n hn).program.oracleWires =
      (EncodedExtractionController.publicTest H prepare queries n verify).program.oracleWires := by
    simp only [EncodedKEEncryption.oracleWires_eq_cost]
    simp [EncodedExtractionController.extraction, EncodedExtractionController.countRun,
      EncodedExtractionController.publicTest, Circuit.keepInput, Circuit.ofNand]
  refine ⟨hc,hg,hcall,ho,?_⟩
  have hew := (EncodedExtractionController.extraction H prepare queries n hn).program.wire_count
  have htw := (EncodedExtractionController.publicTest H prepare queries n verify).program.wire_count
  omega

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)

/-- Pointwise domination by original T, at the very same actual sample count. -/
theorem witness_resources_le (n : Nat) (hn : 0<n) :
    let E := EncodedOriginalRecoveryWitness.circuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT n hn
    let T := EncodedOriginalExtraction.circuit (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT n hn
    E.program.constants = T.program.constants ∧ E.program.gates ≤ T.program.gates ∧
      E.program.calls = T.program.calls ∧ E.program.oracleWires = T.program.oracleWires ∧
      E.wires ≤ T.wires := by
  apply extraction_resources_le_publicTest
  rw [EncodedOriginalPublicTest.circuit_gates, CountVerifierCircuit.circuit_gates,
    CountExtractorCircuit.circuit_gates]
  change CountExtractorCircuit.gateBudget (ConcreteKEExtraction.L g N) n ≤
    _ + (CountExtractorCircuit.gateBudget (ConcreteKEExtraction.L g N) n + 3 + _)
  omega

section Family
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)

include hm hr hk hfg hkey hcode hresponse hd in
/-- The actual witness controller has the prescribed original inverse-threshold
sample schedule; its efficiency is a conclusion from component dimensions. -/
theorem witness_polynomiallyBounded :
    let E := fun N => EncodedOriginalRecoveryWitness.circuit (keyWidth := keyWidth N)
      (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
      (g N) N (imageOT N)
      (CountVerifierTM2Generated.samples s a m
        (fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N) g Ca da N)
      (CountVerifierTM2Generated.samples_pos s a m
        (fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N) g Ca da hCa N)
    PolynomiallyBounded (fun N => originalPublicWidth (g N) N (keyWidth N)) ∧
      PolynomiallyBounded (fun N => (E N).program.constants) ∧
      PolynomiallyBounded (fun N => (E N).program.gates) ∧
      PolynomiallyBounded (fun N => (E N).program.calls) ∧
      PolynomiallyBounded (fun N => (E N).program.oracleWires) ∧
      PolynomiallyBounded (fun N => (E N).wires) := by
  dsimp only
  obtain ⟨hi,hc,hg,hcalls,ho,hw⟩ :=
    EncodedOriginalControllerResources.source_resources_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
      hm hr hk hfg hkey hcode hresponse hd
  have he (N : Nat) := witness_resources_le (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) _ (CountVerifierTM2Generated.samples_pos s a m
      (fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N) g Ca da hCa N)
  exact ⟨hi, polynomiallyBounded_of_le hc (fun N => (he N).1.le),
    polynomiallyBounded_of_le hg (fun N => (he N).2.1),
    polynomiallyBounded_of_le hcalls (fun N => (he N).2.2.1.le),
    polynomiallyBounded_of_le ho (fun N => (he N).2.2.2.1.le),
    polynomiallyBounded_of_le hw (fun N => (he N).2.2.2.2)⟩

include hm hr hk hfg hkey hcode hresponse hd in
/-- Retaining the full extraction output and regenerating the real public
context preserves polynomial resources, without rerunning the extractor. -/
theorem rebuild_polynomiallyBounded :
    let C := fun N => EncodedOriginalRecoveryWitness.rebuildCircuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N)
      (responseWidth := responseWidth N) (dWidth := dWidth N)
      (g N) N (imageOT N) (inverseThreshold Ca da N) (N+2)
      (inverseThreshold_pos Ca da N hCa) (by omega)
    PolynomiallyBounded (fun N => (C N).program.constants) ∧
      PolynomiallyBounded (fun N => (C N).program.gates) ∧
      PolynomiallyBounded (fun N => (C N).program.calls) ∧
      PolynomiallyBounded (fun N => (C N).program.oracleWires) := by
  obtain ⟨_,hc,hg,hcalls,ho,_⟩ := witness_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd
  simp only [CountVerifierTM2Generated.samples, WrapperResources.sampleCount,
    EncodedCommonOracle.Original.Resources.payloadLength] at hc hg hcalls ho
  have hrc := EncodedSourceIORegeneration.constants_polynomiallyBounded s a m keyWidth g hm
  have hrg := EncodedSourceIORegeneration.gates_polynomiallyBounded s a m keyWidth g hm
  have hrq := EncodedSourceIORegeneration.calls_polynomiallyBounded s a m keyWidth g hm
  have hro := EncodedSourceIORegeneration.oracleWires_polynomiallyBounded s a m keyWidth g hm hkey
  dsimp only
  constructor
  · simpa only [EncodedOriginalRecoveryWitness.rebuildCircuit, ConcreteKEExtraction.L,
      EncodedSourceIORegeneration.sourceTest_constants, Circuit.keepInput,
      EncodedSourceIORegeneration.circuit_constants] using polynomiallyBounded_add hrc hc
  constructor
  · simpa only [EncodedOriginalRecoveryWitness.rebuildCircuit, ConcreteKEExtraction.L,
      EncodedSourceIORegeneration.sourceTest_gates, Circuit.keepInput,
      EncodedSourceIORegeneration.circuit_gates] using polynomiallyBounded_add hrg hg
  constructor
  · simpa only [EncodedOriginalRecoveryWitness.rebuildCircuit, ConcreteKEExtraction.L,
      EncodedSourceIORegeneration.sourceTest_calls, Circuit.keepInput,
      EncodedSourceIORegeneration.circuit_calls] using polynomiallyBounded_add hrq hcalls
  · simpa only [EncodedOriginalRecoveryWitness.rebuildCircuit, ConcreteKEExtraction.L,
      EncodedSourceIORegeneration.sourceTest_oracleWires, Circuit.keepInput,
      EncodedSourceIORegeneration.circuit_oracleWires] using polynomiallyBounded_add hro ho
end Family
end NuSeal.EncodedOriginalRecoveryResources

#print axioms NuSeal.EncodedOriginalRecoveryResources.extraction_resources_le_publicTest
#print axioms NuSeal.EncodedOriginalRecoveryResources.witness_resources_le
#print axioms NuSeal.EncodedOriginalRecoveryResources.witness_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.rebuild_polynomiallyBounded
