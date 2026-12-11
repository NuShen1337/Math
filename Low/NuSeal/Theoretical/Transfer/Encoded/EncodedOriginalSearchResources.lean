import Theoretical.Transfer.Encoded.EncodedOriginalSearchRebuild
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumProgramsResourcesSource

/-! Polynomial resources for the direct run-and-verify test and its entire
source regeneration wrapper, derived from the actual Comp/verification DAG,
fair sampler, honest first-message circuit, and supplied finite search code. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchResources
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedOriginalPayload hiding Bits

section Family
variable {s a m keyWidth outerRT outerST responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchPublicT.Searcher (g N) N (keyWidth N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : QuantumOracleBackend.PolynomialFamily search)

include hm in
theorem verifier_gates_polynomial :
    PolynomiallyBounded (fun N => (EncodedOriginalSearchVerifier.circuit (g N) N (keyWidth N)).gates) := by
  have hn := generated_n_polynomiallyBounded s a m g hm
  have hc := parameter_coefficients_polynomiallyBounded _ hn
  have hf := parameter_fieldWidth_polynomiallyBounded _ hn
  have hb := parameter_magnitudeWidth_polynomiallyBounded _ hn
  have hk := generated_kappa_polynomiallyBounded s a m (fun _ => 0) g hm (polynomiallyBounded_const 0)
  have hr := polynomiallyBounded_of_le
    (CountVerifierTM2Resources.gatePolynomial_polynomiallyBounded hn hc hf hb hk)
    (fun N => KERelationCircuit.relationCircuit_polynomial_bound
      (CompiledPublicStatement.fixedLayout (g N) N) (CompiledPublicStatement.fixedKappa (g N) N 0))
  simp only [EncodedOriginalSearchVerifier.circuit_gates]
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (ConstructedPublicTestCircuit.statement_gates_polynomiallyBounded s a m (fun _ => 0) g hm)
      (polynomiallyBounded_const 3)) hr

@[simp] theorem test_constants (N : Nat) :
    (EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N)).program.constants = 1 := by
  simp [EncodedOriginalSearchPublicT.circuit, Circuit.keepInput, Circuit.ofNand]

@[simp] theorem test_gates (N : Nat) :
    (EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N)).program.gates =
      (EncodedOriginalSearchVerifier.circuit (g N) N (keyWidth N)).gates := by
  simp [EncodedOriginalSearchPublicT.circuit, Circuit.keepInput, Circuit.ofNand]
  rfl

@[simp] theorem test_oracleCost (N : Nat) :
    (EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N)).program.oracleCost
      (fun op => (EncodedOriginalSearchPublicT.implementation (g N) N (keyWidth N) (search N) op).measuredResource) =
    (search N).measuredResource := by
  simp [EncodedOriginalSearchPublicT.circuit, EncodedOriginalSearchPublicT.implementation,
    Circuit.keepInput, Circuit.ofNand]

theorem test_cost (N : Nat)
    (price : (EncodedOriginalSearchPublicT.signature (g N) N (keyWidth N)).Op → Nat) :
    (EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N)).program.oracleCost price = price () := by
  simp [EncodedOriginalSearchPublicT.circuit, Circuit.keepInput, Circuit.ofNand]

include hm hkey hsearch in
theorem publicTest_polynomial : QuantumOracleBackend.PolynomialFamily
    (fun N => EncodedOriginalSearchPublicT.compile (g N) N (keyWidth N) (search N)) := by
  apply QuantumOracleBackend.flatCompiled_polynomialFamily
    (fun N => EncodedOriginalSearchPublicT.implementation (g N) N (keyWidth N) (search N))
    (fun N => EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N))
  · exact originalPublicWidth_polynomiallyBounded s a m keyWidth g
      (polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)) hm hkey
  · exact polynomiallyBounded_const 1
  · simpa only [test_constants] using polynomiallyBounded_const 1
  · simpa only [test_gates] using verifier_gates_polynomial g hm
  · simpa only [EncodedOriginalSearchPublicT.circuit_calls] using polynomiallyBounded_const 1
  · simpa only [test_oracleCost, QuantumOracleBackend.PolynomialFamily] using hsearch

include hm hkey houterRT hfirst hsearch in
theorem sourceTest_polynomial : QuantumOracleBackend.PolynomialFamily
    (fun N => EncodedOriginalSearchRebuild.compileTest (g N) N (keyWidth N) (ot N) (search N)) := by
  let C := fun N => EncodedOriginalSearchRebuild.testCircuit (g N) N (keyWidth N)
  let impl := fun N => EncodedOriginalSearchRebuild.implementation (g N) N (keyWidth N) (ot N) (search N)
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hreg := polynomiallyBounded_add (polynomiallyBounded_const 1) hL
  have hc : PolynomiallyBounded (fun N => (C N).program.constants) := by
    simpa only [C, EncodedOriginalSearchRebuild.testCircuit,
      EncodedSourceIORegeneration.sourceTest_constants, test_constants] using
      polynomiallyBounded_add hreg (polynomiallyBounded_const 1)
  have hg : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C, EncodedOriginalSearchRebuild.testCircuit,
      EncodedSourceIORegeneration.sourceTest_gates, test_gates,
      EncodedOriginalPublicGeneration.publicCircuit_gates] using
      polynomiallyBounded_add (EncodedOriginalPublicGeneration.gates_polynomiallyBounded s a m g hm)
        (verifier_gates_polynomial g hm)
  have hq : PolynomiallyBounded (fun N => (C N).program.calls) := by
    simpa only [C, EncodedOriginalSearchRebuild.testCircuit,
      EncodedSourceIORegeneration.sourceTest_calls, EncodedOriginalSearchPublicT.circuit_calls] using
      polynomiallyBounded_add hreg (polynomiallyBounded_const 1)
  have htape := QuantumOracleBackend.fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
  have hrecv := EncodedOTPrograms.Programs.receiverFirstQuantum_polynomialFamily ot houterRT hkey hfirst
  have hp : PolynomiallyBounded (fun N => (C N).program.oracleCost
      (fun op => (impl N op).measuredResource)) := by
    simpa only [C, EncodedOriginalSearchRebuild.testCircuit,
      EncodedSourceIORegeneration.sourceTest_oracleCost, impl,
      EncodedOriginalSearchRebuild.implementation, QuantumOracleBackend.sumImplementation,
      EncodedOriginalSearchRebuild.regenerationImplementation, Function.comp_apply, test_cost,
      EncodedOriginalSearchPublicT.implementation] using
      polynomiallyBounded_add (polynomiallyBounded_add htape (polynomiallyBounded_mul hL hrecv)) hsearch
  exact QuantumOracleBackend.flatCompiled_polynomialFamily impl C hs
    (polynomiallyBounded_const 1) hc hg hq hp

end Family
end NuSeal.EncodedOriginalSearchResources

#print axioms NuSeal.EncodedOriginalSearchResources.verifier_gates_polynomial
#print axioms NuSeal.EncodedOriginalSearchResources.publicTest_polynomial
#print axioms NuSeal.EncodedOriginalSearchResources.sourceTest_polynomial
