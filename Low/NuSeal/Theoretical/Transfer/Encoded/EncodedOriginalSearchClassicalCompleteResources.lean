import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalResources
import Theoretical.Recovery.EncodedClassicalOriginalRecoveryResources
import Theoretical.Recovery.EncodedOriginalRecoveryResourcesComplete
import Theoretical.Source.SourceProgramSerializationResources

/-! The classical direct-search source solver is a real fair-tape NAND program with a derived
complete resource bound. The bound includes every full independent trial,
source serialization, actual primitives, raw-matrix checking, and emitted
first-checked answer. No whole-wrapper implementation is a hypothesis. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalCompleteResources
open EncodedOracleDAG WrapperResources NandMachineFamilyResources SourceProgramSerialization
open EncodedOriginalPayload hiding Bits
open EncodedOriginalRecoveryResources
open EncodedClassicalOriginalPrimitives

def syntaxBudgetAt {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N keyWidth generatorGates : Nat) : Nat :=
  8 + 2*CompiledPublicData.length g N + generatorGates +
    (EncodedOriginalPublicGeneration.publicCircuit g N keyWidth).gates

def primitiveBudgetAt {s a m N keyWidth outerRT outerST responseWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
    (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth)
    (isolationWidth sourceCost : Nat) : Nat :=
  (EncodedClassicalOriginalPrimitives.fairBits isolationWidth).measuredResource + sourceCost +
    (EncodedClassicalOriginalPrimitives.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)).measuredResource +
    (receiverFirst ot).measuredResource + search.measuredResource

def castPrimitiveInput {a b s : Nat} (h : a=b) (p : ClassicalOracleBackend.Primitive a s) :
    ClassicalOracleBackend.Primitive b s := h ▸ p
@[simp] theorem castPrimitiveInput_measuredResource {a b s : Nat}
    (h : a=b) (p : ClassicalOracleBackend.Primitive a s) :
    (castPrimitiveInput h p).measuredResource = p.measuredResource := by cases h; rfl

def castSearcher {s a b m N keyWidth : Nat} (h : a=b) {g : Compiler.EvaluatorGraph s a m}
    (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth) :
    EncodedOriginalSearchClassicalPrograms.Searcher (castGraph h g) N keyWidth := by cases h; exact search

@[simp] theorem castSearcher_resource {s a b m N keyWidth : Nat} (h : a=b)
    {g : Compiler.EvaluatorGraph s a m} (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth) :
    (castSearcher h search).measuredResource = search.measuredResource := by cases h; rfl

@[simp] theorem syntaxBudgetAt_cast {s a b m : Nat} (h : a=b)
    (g : Compiler.EvaluatorGraph s a m) (N keyWidth gates : Nat) :
    syntaxBudgetAt (castGraph h g) N keyWidth gates = syntaxBudgetAt g N keyWidth gates := by cases h; rfl

@[simp] theorem primitiveBudgetAt_cast {s a b m N keyWidth outerRT outerST responseWidth : Nat}
    (h : a=b) {g : Compiler.EvaluatorGraph s a m}
    (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
    (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth) (tape sourceCost : Nat) :
    primitiveBudgetAt ot (castSearcher h search) tape sourceCost = primitiveBudgetAt ot search tape sourceCost := by
  cases h
  rfl

section Pointwise
variable {N : Nat} (hN : 16≤N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {outerRT outerST keyWidth responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth)
  (source : ClassicalOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

set_option backward.isDefEq.respectTransparency false in
theorem trial_flatSteps : QuantumOracleBackend.flatSteps
    (EncodedOriginalSearchTrials.circuit (keyWidth := keyWidth) hN g).program =
      syntaxBudgetAt g N keyWidth (sourceGates hN) := by
  simp [QuantumOracleBackend.flatSteps, EncodedOriginalSearchTrials.circuit,
    EncodedOriginalSearchSource.circuit, EncodedOriginalSearchRebuild.witnessCircuit,
    EncodedSourceIORegeneration.sourceTest_constants, EncodedSourceIORegeneration.sourceTest_gates,
    EncodedSourceIORegeneration.sourceTest_calls, Circuit.keepInput, Circuit.ofNand,
    syntaxBudgetAt, sourceGates, NandArithmetic.Circuit.gates]
  omega

set_option backward.isDefEq.respectTransparency false in
theorem implementation_le (op : (EncodedOriginalSearchTrials.signature (keyWidth := keyWidth) hN g).Op) :
    (EncodedOriginalSearchClassicalPrograms.trialImplementation hN g ot search source op).measuredResource ≤
      primitiveBudgetAt ot search
        (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
        source.measuredResource := by
  rcases op with (op | (op | (op | op)))
  · simp only [EncodedOriginalSearchClassicalPrograms.trialImplementation, sumImplementation,
      primitiveBudgetAt]
    omega
  · simp only [EncodedOriginalSearchClassicalPrograms.trialImplementation, EncodedOriginalSearchClassicalPrograms.sourceImplementation,
      sumImplementation, primitiveBudgetAt]
    omega
  · cases op <;> simp only [EncodedOriginalSearchClassicalPrograms.trialImplementation,
      EncodedOriginalSearchClassicalPrograms.sourceImplementation, EncodedOriginalSearchClassicalPrograms.rebuildImplementation,
      EncodedOriginalSearchClassicalPrograms.regenerationImplementation, sumImplementation,
      primitiveBudgetAt] <;> omega
  · simp only [EncodedOriginalSearchClassicalPrograms.trialImplementation, EncodedOriginalSearchClassicalPrograms.sourceImplementation,
      EncodedOriginalSearchClassicalPrograms.rebuildImplementation, EncodedOriginalSearchClassicalPrograms.testImplementation,
      sumImplementation, primitiveBudgetAt]
    omega

theorem complete_flat_measuredResource_le (R : Nat) :
    let I := EncodedOriginalSearchTrials.matrixWidth N
    let O := SourcePaddingCircuit.originalLength N hN+1
    let S := R*syntaxBudgetAt g N keyWidth (sourceGates hN) +
      EncodedOriginalRecoveryOutput.checkedGateBound hN g R
    let P := S*primitiveBudgetAt ot search
      (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)) source.measuredResource
    (EncodedOriginalSearchClassicalPrograms.compileComplete hN g ot search source R).measuredResource ≤
      EncodedClassicalOriginalBackendBudget.compileBudget (I+O+(I+S+P)+S+P) := by
  dsimp only
  let C := EncodedOriginalSearchComplete.circuit (keyWidth := keyWidth) hN g R
  let S := R*syntaxBudgetAt g N keyWidth (sourceGates hN) +
    EncodedOriginalRecoveryOutput.checkedGateBound hN g R
  let P := S*primitiveBudgetAt ot search
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN)) source.measuredResource
  have hs : QuantumOracleBackend.flatSteps C.program ≤ S := by
    have ht := congrArg (R*·) (trial_flatSteps (keyWidth := keyWidth) hN g)
    have hc := EncodedOriginalRecoveryOutput.checkedCircuit_gates_le hN g keyWidth R
    have hrew := NandArithmetic.gates_rewireProgram
      (EncodedOriginalRecoveryOutput.checkedCircuit hN g keyWidth R).program
      (EncodedOriginalSearchComplete.outputWire (keyWidth := keyWidth) hN g R)
    change (NandArithmetic.rewireProgram
      (EncodedOriginalRecoveryOutput.checkedCircuit hN g keyWidth R).program
      (EncodedOriginalSearchComplete.outputWire (keyWidth := keyWidth) hN g R)).program.gates =
      (EncodedOriginalRecoveryOutput.checkedCircuit hN g keyWidth R).gates at hrew
    simp only [QuantumOracleBackend.flatSteps, Nat.mul_add] at ht
    simp [C, EncodedOriginalSearchComplete.circuit, EncodedOriginalSearchTrials.bundleCircuit,
      QuantumOracleBackend.flatSteps, Circuit.keepInput, Circuit.ofNand,
      NandArithmetic.Circuit.relabel]
    dsimp only [S]
    omega
  have hcall : C.program.calls ≤ S := by unfold QuantumOracleBackend.flatSteps at hs; omega
  have hp : C.program.oracleCost
      (fun op => (EncodedOriginalSearchClassicalPrograms.trialImplementation hN g ot search source op).measuredResource) ≤ P :=
    (EncodedExtractionController.Resources.program_cost_le_calls C.program _ _
      (implementation_le hN g ot search source)).trans (Nat.mul_le_mul_right _ hcall)
  have hw := EncodedClassicalOriginalRecoveryResources.source_wires_le
    (EncodedOriginalSearchClassicalPrograms.trialImplementation hN g ot search source) C.program
  unfold EncodedOriginalSearchClassicalPrograms.compileComplete
  apply EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
  change _ ≤ EncodedOriginalSearchTrials.matrixWidth N+(SourcePaddingCircuit.originalLength N hN+1)+
    (EncodedOriginalSearchTrials.matrixWidth N+S+P)+S+P
  unfold QuantumOracleBackend.flatSteps at hs
  dsimp only [C] at hs hp hw
  unfold QuantumOracleBackend.flatSteps
  simp only [ClassicalOracleBackend.Primitive.measuredResource] at *
  omega
end Pointwise

section Family
variable {s m keyWidth outerRT outerST responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchClassicalPrograms.Searcher (g N) N (keyWidth N))
  (source : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (hsource : ClassicalOracleBackend.PolynomialFamily source)

set_option linter.defProp false in
def lengthEq (N : Nat) (hN : 16≤N) :
    SourceProgramSerialization.sourceFamilyLength N = SourcePaddingCircuit.originalLength N hN := by
  simp [SourceProgramSerialization.sourceFamilyLength, hN]

set_option linter.defProp false in
def descriptorEq (N : Nat) (hN : 16≤N) :
    UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N) = SourcePaddingCircuit.originalDescriptorLength N hN := by
  simp [SourceProgramSerialization.sourceFamilyLength, SourceProgramSerialization.sourceFamilyCapacity, hN]
  rfl

include hm hkey houterRT hfirst hsearch hsource in
theorem actual_program_polynomial_envelope (Ce de : Nat) (hCe : 0<Ce) :
    ∃ bound : Monomial, ∀ N (hN : 16≤N),
      let g0 := castGraph (lengthEq N hN) (g N)
      let search0 := castSearcher (lengthEq N hN) (search N)
      let source0 := castPrimitiveInput (descriptorEq N hN) (source N)
      (EncodedOriginalSearchClassicalPrograms.compileComplete hN g0 (ot N) search0 source0
        (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
          (inverseThreshold Ce de N))).measuredResource ≤ bound.eval N := by
  let R := fun N => FiniteMain.Algorithms.repetitionCount
    (SourceProgramSerialization.sourceFamilyLength N) (inverseThreshold Ce de N)
  let G := fun N => 3+FinalSourceMatrixTM2.batchGateBound
    (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)
  let S := fun N => R N*syntaxBudgetAt (g N) N (keyWidth N) (familySourceGates N)+G N
  let P := fun N => S N*primitiveBudgetAt (ot N) (search N)
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourceProgramSerialization.sourceFamilyLength N))
    (source N).measuredResource
  let I := fun N : Nat => N^2*N^2
  let O := fun N => SourceProgramSerialization.sourceFamilyLength N+1
  have hrpt : PolynomiallyBounded R := repetitionCount_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyLength Ce de hCe
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hsyntax : PolynomiallyBounded (fun N => syntaxBudgetAt (g N) N (keyWidth N) (familySourceGates N)) := by
    unfold syntaxBudgetAt
    exact polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 8)
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hL)) familySourceGates_polynomiallyBounded)
      (by simpa only [EncodedOriginalPublicGeneration.publicCircuit_gates] using
        EncodedOriginalPublicGeneration.gates_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hG : PolynomiallyBounded G := by
    have hn := sourceRows_polynomiallyBounded
    have hlen := CompilerSignedPayload.compiledInputLength_polynomiallyBounded g hm
    have hcheck := FinalSourceMatrixCircuit.gateBound_polynomiallyBounded hn
      (polynomiallyBounded_const 256) hn sourceFamilyMagnitude_polynomiallyBounded
    have hbase : PolynomiallyBounded (fun N => FinalSourceMatrixTM2.gateBound
        (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N)) :=
      polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 500)
          (polynomiallyBounded_pow (polynomiallyBounded_add hlen (polynomiallyBounded_const 1)) 5))
        (polynomiallyBounded_mul (polynomiallyBounded_const 4) familySourceLength_polynomiallyBounded))
        (polynomiallyBounded_const 3)) hcheck
    exact polynomiallyBounded_add (polynomiallyBounded_const 3)
      (polynomiallyBounded_add (polynomiallyBounded_mul hrpt
        (polynomiallyBounded_add hbase (polynomiallyBounded_mul (polynomiallyBounded_const 8)
          (polynomiallyBounded_add familySourceLength_polynomiallyBounded (polynomiallyBounded_const 1)))))
        (polynomiallyBounded_const 3))
  have hS : PolynomiallyBounded S := polynomiallyBounded_add (polynomiallyBounded_mul hrpt hsyntax) hG
  have hprim := polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _
      (isolationTape_polynomiallyBounded _ SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded)) hsource)
    (EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _ (EncodedOriginalPublicGeneration.tape_polynomiallyBounded
      s SourceProgramSerialization.sourceFamilyLength m g hm)))
    (EncodedClassicalOriginalPrimitives.receiverFirst_polynomialFamily ot houterRT hkey hfirst)) hsearch
  have hP : PolynomiallyBounded P := polynomiallyBounded_mul hS hprim
  have hI : PolynomiallyBounded I := polynomiallyBounded_mul sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
  have hO : PolynomiallyBounded O := polynomiallyBounded_add
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded (polynomiallyBounded_const 1)
  obtain ⟨bound,hbound⟩ := polynomiallyBounded_comp (f := EncodedClassicalOriginalBackendBudget.compileBudget)
    EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add hI hO) (polynomiallyBounded_add (polynomiallyBounded_add hI hS) hP)) hS) hP)
  refine ⟨bound,fun N hN => ?_⟩
  dsimp only
  apply (complete_flat_measuredResource_le hN (castGraph (lengthEq N hN) (g N))
    (ot N) (castSearcher (lengthEq N hN) (search N))
    (castPrimitiveInput (descriptorEq N hN) (source N)) _).trans
  have hrad : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by simp [sourceFamilyRadius,hN]
  simpa only [I,O,S,P,R,G,EncodedOriginalSearchTrials.matrixWidth,
    syntaxBudgetAt_cast,primitiveBudgetAt_cast,castPrimitiveInput_measuredResource,
    EncodedOriginalRecoveryOutput.checkedGateBound,compiledInputLength_cast,
    familySourceGates_eq N hN,lengthEq N hN,hrad] using hbound N

end Family
end NuSeal.EncodedOriginalSearchClassicalCompleteResources

#print axioms NuSeal.EncodedOriginalSearchClassicalCompleteResources.complete_flat_measuredResource_le
#print axioms NuSeal.EncodedOriginalSearchClassicalCompleteResources.actual_program_polynomial_envelope
