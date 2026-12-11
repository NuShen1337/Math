import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalPrograms
import Theoretical.Transfer.Encoded.EncodedOriginalSearchResources

/-! Polynomial measured bounds for the actual classical direct-search tests.
The public Comp/relation DAG is shared; all primitive prices and resulting
admissible programs are classical fair-tape NAND algorithms. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalResources
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedOriginalPayload hiding Bits
open EncodedOriginalSearchClassicalPrograms EncodedClassicalOriginalPrimitives
open EncodedOriginalSearchResources

section Family
variable {s a m keyWidth outerRT outerST responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, Searcher (g N) N (keyWidth N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)

include hm hkey hsearch in
theorem publicTest_polynomial : ClassicalOracleBackend.PolynomialFamily
    (fun N => compileTest (g N) N (keyWidth N) (search N)) := by
  apply EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily
    (fun N => testImplementation (g N) N (keyWidth N) (search N))
    (fun N => EncodedOriginalSearchPublicT.circuit (g N) N (keyWidth N))
  · exact originalPublicWidth_polynomiallyBounded s a m keyWidth g
      (polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)) hm hkey
  · exact polynomiallyBounded_const 1
  · simpa only [test_constants] using polynomiallyBounded_const 1
  · simpa only [test_gates] using verifier_gates_polynomial g hm
  · obtain ⟨bound, hbound⟩ := hsearch
    refine ⟨bound, fun N => ?_⟩
    simpa only [test_cost, testImplementation] using hbound N

include hm hkey houterRT hfirst hsearch in
theorem sourceTest_polynomial : ClassicalOracleBackend.PolynomialFamily
    (fun N => compileSourceTest (g N) N (keyWidth N) (ot N) (search N)) := by
  let C := fun N => EncodedOriginalSearchRebuild.testCircuit (g N) N (keyWidth N)
  let impl := fun N => rebuildImplementation (g N) N (keyWidth N) (ot N) (search N)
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
  have htape := fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
  have hrecv := receiverFirst_polynomialFamily ot houterRT hkey hfirst
  have hp : PolynomiallyBounded (fun N => (C N).program.oracleCost
      (fun op => ClassicalOracleBackend.measuredResource (impl N op))) := by
    simpa only [C, EncodedOriginalSearchRebuild.testCircuit,
      EncodedSourceIORegeneration.sourceTest_oracleCost, impl,
      rebuildImplementation, sumImplementation, regenerationImplementation,
      Function.comp_apply, test_cost, testImplementation] using
      polynomiallyBounded_add (polynomiallyBounded_add htape (polynomiallyBounded_mul hL hrecv)) hsearch
  exact EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl C hs
    (polynomiallyBounded_const 1) hc hg hp

end Family
end NuSeal.EncodedOriginalSearchClassicalResources

#print axioms NuSeal.EncodedOriginalSearchClassicalResources.publicTest_polynomial
#print axioms NuSeal.EncodedOriginalSearchClassicalResources.sourceTest_polynomial
