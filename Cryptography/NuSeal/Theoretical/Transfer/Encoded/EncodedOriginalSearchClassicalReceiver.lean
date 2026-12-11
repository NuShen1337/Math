import Theoretical.Transfer.Encoded.EncodedOriginalSearchReceiver
import Theoretical.Primitives.EncodedClassicalOriginalReceiverResources

/-! Classical fair-tape NAND implementation of the direct-search receiver
challenge. Every primitive and the complete tester are classical; the quantum
inclusion is used solely for exact equality with the proved finite law. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalReceiver
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalPayload hiding Bits
open EncodedClassicalOriginalPrimitives

section Pointwise
variable {s a m outerRT outerST keyWidth responseWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m) (N capacity : Nat) (seed : Fin a)
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : ClassicalOracleBackend.Primitive (originalPublicWidth g N keyWidth) (CompiledPublicData.length g N))
  (source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s)

def implementation := sumImplementation
  (sumImplementation (EncodedClassicalOriginalReceiver.contextImplementation g N capacity source)
    (EncodedClassicalOriginalReceiver.receiverImplementation ot))
  (fun _ : (EncodedOriginalSearchPublicT.signature g N keyWidth).Op => search)

set_option backward.isDefEq.respectTransparency false in
theorem implementation_law_eq :
    ClassicalOracleBackend.semantics (implementation g N capacity ot search source) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchReceiver.implementation g N capacity ot
        (QuantumOracleBackend.fromClassical search) (QuantumOracleBackend.fromClassical source)) := by
  rw [implementation, EncodedOriginalSearchReceiver.implementation,
    semantics_sumImplementation, semantics_sumImplementation,
    QuantumOracleBackend.semantics_sumImplementation, QuantumOracleBackend.semantics_sumImplementation,
    EncodedClassicalOriginalReceiver.contextImplementation_law_eq,
    EncodedClassicalOriginalReceiver.receiverImplementation_law_eq]
  have ht : ClassicalOracleBackend.semantics
      (fun _ : (EncodedOriginalSearchPublicT.signature g N keyWidth).Op => search) =
      QuantumOracleBackend.semantics (EncodedOriginalSearchPublicT.implementation g N keyWidth
        (QuantumOracleBackend.fromClassical search)) := by
    funext op x
    exact (QuantumOracleBackend.fromClassical_law search x).symm
  rw [ht]

def compileTest (j : Fin (CompiledPublicData.length g N)) : ClassicalOracleBackend.Primitive keyWidth 1 :=
  ClassicalOracleBackend.compiledPrimitive (implementation g N capacity ot search source)
    (EncodedOriginalSearchReceiver.circuit (keyWidth := keyWidth) g N capacity seed j)

theorem compileTest_law_eq (j : Fin (CompiledPublicData.length g N)) (x : Bits keyWidth) :
    (compileTest g N capacity seed ot search source j).law x =
    (EncodedOriginalSearchReceiver.compileTest g N capacity seed ot
      (QuantumOracleBackend.fromClassical search) (QuantumOracleBackend.fromClassical source) j).law x := by
  rw [compileTest, ClassicalOracleBackend.compiledPrimitive_law, implementation_law_eq,
    EncodedOriginalSearchReceiver.compileTest, QuantumOracleBackend.flatCompile_law]
end Pointwise

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, ClassicalOracleBackend.Primitive (originalPublicWidth (g N) N (keyWidth N))
    (CompiledPublicData.length (g N) N))
  (source : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (hsource : ClassicalOracleBackend.PolynomialFamily source)

set_option maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
include hm hkey houterRT hfirst hsearch hsource in
theorem primitive_family_envelope :
    ∃ bound : Monomial, ∀ N op,
      (implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
        (ot N) (search N) (source N) op).measuredResource ≤ bound.eval N := by
  have hpoint := fairBits_polynomialFamily _ SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
  have htape := fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hrecv : ClassicalOracleBackend.PolynomialFamily (fun N => (ot N).receiverClassical) :=
    ClassicalOracleBackend.polynomialFamily_of_dimensions _ (polynomiallyBounded_const 1) houterRT hkey hfirst
  obtain ⟨bound,hbound⟩ := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hpoint hsource) htape) hrecv) hsearch
  refine ⟨bound,fun N op => ?_⟩
  have hb := hbound N
  dsimp only at hb
  rcases op with ((op | op) | op)
  · cases op <;> simp only [implementation, sumImplementation,
      EncodedClassicalOriginalReceiver.contextImplementation, ClassicalOracleBackend.Primitive.measuredResource] <;> omega
  · simp only [implementation, sumImplementation,
      EncodedClassicalOriginalReceiver.receiverImplementation, ClassicalOracleBackend.Primitive.measuredResource]
    omega
  · simp only [implementation, sumImplementation, ClassicalOracleBackend.Primitive.measuredResource]
    omega

set_option maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
include hm hkey houterRT hfirst hsearch hsource in
theorem family_polynomial (j : ∀ N, Fin (CompiledPublicData.length (g N) N)) :
    ClassicalOracleBackend.PolynomialFamily (fun N =>
      compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
        (SourceProgramSerialization.sourceFamilySeed N) (ot N) (search N) (source N) (j N)) := by
  let C := fun N => EncodedOriginalQuantumReceiverFamily.contextCircuit (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (SourceProgramSerialization.sourceFamilySeed N)
  let T := fun N => EncodedOriginalSearchReceiver.publicT (keyWidth := keyWidth N) (g N) N
  let c := fun N => EncodedOriginalSearchReceiver.circuit (keyWidth := keyWidth N) (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (SourceProgramSerialization.sourceFamilySeed N) (j N)
  let impl := fun N => implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (ot N) (search N) (source N)
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hpoint := SourceProgramSerialization.point_generatorGates_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyLength SourceProgramSerialization.sourceFamilyCapacity
    SourceProgramSerialization.sourceFamilySeed SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded
  have hgC : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C,EncodedOriginalQuantumReceiverFamily.contextCircuit_gates] using polynomiallyBounded_add hpoint
      (EncodedReceiverChallengeOriginalContext.generationCircuit_gates_polynomiallyBounded
        s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hcT : PolynomiallyBounded (fun N => (T N).program.constants) := by
    simpa only [T,EncodedOriginalSearchReceiver.publicT,Circuit.constants_relabel,
      EncodedOriginalSearchResources.test_constants] using polynomiallyBounded_const 1
  have hgT : PolynomiallyBounded (fun N => (T N).program.gates) := by
    simpa only [T,EncodedOriginalSearchReceiver.publicT,Circuit.gates_relabel,
      EncodedOriginalSearchResources.test_gates] using EncodedOriginalSearchResources.verifier_gates_polynomial g hm
  have hcallsT : PolynomiallyBounded (fun N => (T N).program.calls) := by
    simpa only [T,EncodedOriginalSearchReceiver.publicT,Circuit.calls_relabel,
      EncodedOriginalSearchPublicT.circuit_calls] using polynomiallyBounded_const 1
  have hc : PolynomiallyBounded (fun N => (c N).program.constants) := by
    simpa only [c,EncodedOriginalSearchReceiver.circuit,EncodedReceiverChallenge.circuit_constants,
      EncodedOriginalQuantumReceiverFamily.contextCircuit_constants] using
      polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 3)
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hL)) hcT
  have hg : PolynomiallyBounded (fun N => (c N).program.gates) := by
    simpa only [c,EncodedOriginalSearchReceiver.circuit,EncodedReceiverChallenge.circuit_gates,C,T]
      using polynomiallyBounded_add
        (polynomiallyBounded_add hgC (polynomiallyBounded_mul (polynomiallyBounded_const 8) hkey)) hgT
  have hcalls : PolynomiallyBounded (fun N => (c N).program.calls) := by
    simpa only [c,EncodedOriginalSearchReceiver.circuit,EncodedReceiverChallenge.circuit_calls,
      EncodedOriginalQuantumReceiverFamily.contextCircuit_calls] using
      polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 3) hL) hcallsT
  obtain ⟨bound,hbound⟩ := primitive_family_envelope g ot search source hm hkey houterRT hfirst hsearch hsource
  exact EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl c hkey
    (polynomiallyBounded_const 1) hc hg
    (EncodedClassicalOriginalBackendFamilies.oracleCost_polynomiallyBounded c
      (fun N op => (impl N op).measuredResource) hcalls bound hbound)
end Family
end NuSeal.EncodedOriginalSearchClassicalReceiver

#print axioms NuSeal.EncodedOriginalSearchClassicalReceiver.compileTest_law_eq
#print axioms NuSeal.EncodedOriginalSearchClassicalReceiver.family_polynomial
