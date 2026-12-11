import Theoretical.Transfer.Encoded.EncodedOriginalSearchReduction
import Theoretical.Transfer.Encoded.EncodedOriginalSearchResources
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumReceiverFamily

/-! The actual direct-search receiver challenge. Its finite DAG generates the
raw point/source/Comp context, inserts one honest OT challenge, executes one
P→w search, and checks the exact original short-witness relation. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchReceiver
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumReceiverFamily

section Pointwise
variable {s a m outerRT outerST keyWidth responseWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m) (N capacity : Nat) (seed : Fin a)
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)
  (source : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s)

def publicT := (EncodedOriginalSearchPublicT.circuit g N keyWidth).relabel
  (EncodedOriginalPublicGeneration.publicOutputCast g N keyWidth)

def implementation := QuantumOracleBackend.sumImplementation
  (QuantumOracleBackend.sumImplementation (contextImplementation g N capacity source)
    (EncodedReceiverChallenge.honestReceiverImplementation ot))
  (EncodedOriginalSearchPublicT.implementation g N keyWidth search)

def circuit (j : Fin (CompiledPublicData.length g N)) :=
  EncodedReceiverChallenge.circuit (EncodedOriginalPublicGeneration.outputLength g N)
    (CompiledPublicData.length g N) keyWidth (contextCircuit g N capacity seed) j
    (publicT (keyWidth := keyWidth) g N)

def compileTest (j : Fin (CompiledPublicData.length g N)) : QuantumOracleBackend.Primitive keyWidth 1 :=
  QuantumOracleBackend.flatCompile (implementation g N capacity ot search source)
    (circuit (keyWidth := keyWidth) g N capacity seed j)
end Pointwise

attribute [local irreducible] QuantumOracleBackend.flatCompile
  EncodedReceiverChallengeOriginalContext.generationCircuit
  SourceProgramSerialization.pointGenerator EncodedOriginalSearchVerifier.circuit

section Original
variable (N : Nat) (hN : 16 ≤ N) {s m outerRT outerST keyWidth responseWidth : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)
  (source : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

/-- The actual full receiver challenge law, with every original KeyGen branch. -/
theorem compileTest_law (hcorrect : ot.Correct) (j : Fin (CompiledPublicData.length g N))
    (challenge : Bits keyWidth) :
    ((compileTest g N (SourcePaddingCircuit.originalCapacity N hN)
      ⟨0,SourceProgramSerialization.originalLength_pos N hN⟩ ot search source j).law challenge).map
      (fun y => y 0) =
    ((EncodedOriginalSearchReduction.recipe hN g
      (EncodedReceiverChallengeOriginalRawContext.obfuscate N hN source)).receiverExperiment
        (ot.toOT hcorrect).first).challengeTest j
      (EncodedOriginalSearchPublicT.test g N keyWidth search.law) challenge := by
  rw [compileTest, QuantumOracleBackend.flatCompile_law]
  unfold circuit implementation
  rw [QuantumOracleBackend.semantics_sumImplementation,
    QuantumOracleBackend.semantics_sumImplementation,
    EncodedReceiverChallenge.honestReceiverImplementation_semantics ot hcorrect]
  have hctx : QuantumOracleBackend.semantics
      (contextImplementation g N (SourcePaddingCircuit.originalCapacity N hN) source) =
      EncodedReceiverChallengeOriginalRawContext.semantics N hN g source := by
    funext op args
    cases op with
    | uniformPoint => exact QuantumOracleBackend.fairBits_law _ args
    | sourceIO => rfl
    | generationTape => exact QuantumOracleBackend.fairBits_law _ args
  rw [hctx]
  change ((EncodedReceiverChallenge.circuit _ _ _
    (EncodedReceiverChallengeOriginalContext.circuit N hN g) j (publicT g N)).eval
    (sumSemantics (sumSemantics
      (EncodedReceiverChallengeOriginalRawContext.semantics N hN g source)
      (EncodedReceiverChallenge.receiverSemantics (ot.toOT hcorrect))) (fun _ => search.law))
    challenge).map (fun y => y 0) = _
  apply EncodedReceiverChallenge.circuit_refines (ot.toOT hcorrect)
    (EncodedReceiverChallengeOriginalContext.circuit N hN g)
    (EncodedReceiverChallengeOriginalRawContext.semantics N hN g source)
    _ (fun p => EncodedOriginalPublicGeneration.outputBits g N p.1 p.2)
  · exact EncodedReceiverChallengeOriginalRawContext.context_law N hN g source Fin.elim0
  · intro p
    rw [publicT, Circuit.eval_relabel]
    change ((EncodedOriginalSearchPublicT.circuit g N keyWidth).eval (fun _ => search.law)
      (Fin.append (EncodedOriginalPublicGeneration.outputBits g N p.1.1 p.1.2)
        (flattenBlocks p.2) ∘ EncodedOriginalPublicGeneration.publicOutputCast g N keyWidth)).map
      (fun y => y 0) = _
    rw [EncodedOriginalPublicGeneration.outputBits_with_outer]
    exact EncodedOriginalSearchPublicT.circuit_law g N keyWidth search.law p
end Original

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchPublicT.Searcher (g N) N (keyWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : QuantumOracleBackend.PolynomialFamily search)
  (hsource : QuantumOracleBackend.PolynomialFamily source)

include hm hkey houterRT hfirst hsearch hsource in
/-- A measured polynomial bound for the whole receiver challenge program,
including all raw context generation and the exact relation checker. -/
theorem family_polynomial (j : ∀ N, Fin (CompiledPublicData.length (g N) N)) :
    QuantumOracleBackend.PolynomialFamily (fun N =>
      compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
        (SourceProgramSerialization.sourceFamilySeed N) (ot N) (search N) (source N) (j N)) := by
  let C := fun N => contextCircuit (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (SourceProgramSerialization.sourceFamilySeed N)
  let T := fun N => publicT (keyWidth := keyWidth N) (g N) N
  let ctx := fun N => contextImplementation (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (source N)
  let recv := fun N => EncodedReceiverChallenge.honestReceiverImplementation (ot N)
  let test := fun N => EncodedOriginalSearchPublicT.implementation (g N) N (keyWidth N) (search N)
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hcC : PolynomiallyBounded (fun N => (C N).program.constants) := by
    simpa only [C,contextCircuit_constants] using polynomiallyBounded_const 3
  have hcallsC : PolynomiallyBounded (fun N => (C N).program.calls) := by
    simpa only [C,contextCircuit_calls] using polynomiallyBounded_const 3
  have hpoint : PolynomiallyBounded (fun N =>
      (SourceProgramSerialization.pointGenerator (SourceProgramSerialization.sourceFamilyLength N)
        (SourceProgramSerialization.sourceFamilyCapacity N)
        (SourceProgramSerialization.sourceFamilySeed N)).gates) := by
    exact polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_const 3)
        (polynomiallyBounded_mul
          (SourceProgramSerialization.point_descriptionBits_polynomiallyBounded _ _
            SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
            SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded)
          (SourceProgramSerialization.point_selectorBound_polynomiallyBounded _
            SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded)))
      (fun N => SourceProgramSerialization.pointGenerator_gates_le _ _ _)
  have hgC : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C,EncodedOriginalQuantumReceiverFamily.contextCircuit_gates] using polynomiallyBounded_add hpoint
      (EncodedReceiverChallengeOriginalContext.generationCircuit_gates_polynomiallyBounded
        s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hcostC : PolynomiallyBounded (fun N =>
      (C N).program.oracleCost (fun op => (ctx N op).measuredResource)) := by
    simpa only [C,ctx,contextCircuit_primitiveResource] using
      polynomiallyBounded_add (polynomiallyBounded_add
        (QuantumOracleBackend.fairBits_polynomialFamily _
          SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded) hsource)
        (QuantumOracleBackend.fairBits_polynomialFamily _
          (EncodedOriginalPublicGeneration.tape_polynomiallyBounded
            s SourceProgramSerialization.sourceFamilyLength m g hm))
  have hrecv := EncodedReceiverChallenge.honestReceiverImplementation_polynomialResource
    ot houterRT hkey hfirst
  have hcT : PolynomiallyBounded (fun N => (T N).program.constants) := by
    simpa only [T,publicT,Circuit.constants_relabel,EncodedOriginalSearchResources.test_constants]
      using polynomiallyBounded_const 1
  have hgT : PolynomiallyBounded (fun N => (T N).program.gates) := by
    simpa only [T,publicT,Circuit.gates_relabel,EncodedOriginalSearchResources.test_gates]
      using EncodedOriginalSearchResources.verifier_gates_polynomial g hm
  have hcallsT : PolynomiallyBounded (fun N => (T N).program.calls) := by
    simpa only [T,publicT,Circuit.calls_relabel,EncodedOriginalSearchPublicT.circuit_calls]
      using polynomiallyBounded_const 1
  have hcostT : PolynomiallyBounded (fun N =>
      (T N).program.oracleCost (fun op => (test N op).measuredResource)) := by
    simp only [T, publicT, test, Circuit.oracleCost_relabel, EncodedOriginalSearchResources.test_oracleCost]
    exact hsearch
  exact EncodedReceiverChallenge.circuit_quantum_polynomialFamily
    C j T ctx recv test hL hkey hcC hgC hcallsC hcT hgT hcallsT hcostC hrecv hcostT
end Family
end NuSeal.EncodedOriginalSearchReceiver

#print axioms NuSeal.EncodedOriginalSearchReceiver.compileTest_law
#print axioms NuSeal.EncodedOriginalSearchReceiver.family_polynomial
