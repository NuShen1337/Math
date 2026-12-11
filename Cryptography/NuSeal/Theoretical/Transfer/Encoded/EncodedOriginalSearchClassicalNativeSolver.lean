import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalEventual
import Theoretical.Transfer.Encoded.EncodedOriginalSearchNativeSolver

/-! The support-menu source solver is actual classical direct-search recovery.
Only its exact output law is compared with the semantic quantum inclusion;
its security tests and polynomial resources remain wholly classical. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalNativeSolver
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu
open EncodedOriginalSearchClassicalAdmissions

theorem solverNo {N : Nat} (hN : 16 ≤ N) {s m outerRT outerST keyWidth responseWidth : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
    (search : EncodedOriginalSearchClassicalPrograms.Searcher g N keyWidth)
    (source : ClassicalOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)
    (correct : ot.Correct) (R : Nat) :
    SolverNo hN (QuantumOracleBackend.fromClassical
      (EncodedOriginalSearchClassicalPrograms.compileComplete hN g ot search source R)) := by
  intro a hno
  rw [QuantumOracleBackend.fromClassical_law,
    EncodedOriginalSearchClassicalPrograms.compileComplete_law_eq _ _ _ _ _ correct]
  exact EncodedOriginalSearchNativeSolver.solverNo hN g ot (QuantumOracleBackend.fromClassical search)
    (QuantumOracleBackend.fromClassical source) correct R a hno

theorem solverYes_of_success {N : Nat} (hN : 16 ≤ N)
    (solve : ClassicalOracleBackend.Primitive (matrixWidth N) (answerWidth N hN+1))
    (hsuccess : ∀ a : SourcePaddingCircuit.originalInstance N,
      (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
      (2/3 : ℝ) < (solve.law (EncodedOriginalSearchTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalSearchComplete.readAnswer hN packet).isSome = true)) :
    SolverYes hN (QuantumOracleBackend.fromClassical solve) := by
  apply EncodedOriginalSearchNativeSolver.solverYes_of_success
  simpa only [QuantumOracleBackend.fromClassical_law] using hsuccess

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchClassicalPrograms.Searcher (g N) N (keyWidth N))
  (source : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (correct : ∀ N, (ot N).Correct) (Ce de : Nat)

def solver (N : Nat) (hN : 16 ≤ N) :
    ClassicalOracleBackend.Primitive (matrixWidth N) (answerWidth N hN+1) :=
  let data := originalData g ot search source correct N hN
  EncodedOriginalSearchClassicalPrograms.compileComplete hN data.graph data.ot data.search data.source
    (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
      (inverseThreshold Ce de N))

def successIndices : Set Nat :=
  {N | ∃ hlegal : ActualRoleLegalIndex N,
    (inverseThreshold Ce de N : ℝ) ≤
      EncodedOriginalSearchClassicalEventual.successAt g ot search source correct N hlegal.1}

theorem solver_no (N : Nat) (hN : 16 ≤ N) :
    SolverNo hN (QuantumOracleBackend.fromClassical (solver g ot search source correct Ce de N hN)) := by
  unfold solver
  let data := originalData g ot search source correct N hN
  exact solverNo hN data.graph data.ot data.search data.source data.correct _
end Family
end NuSeal.EncodedOriginalSearchClassicalNativeSolver

#print axioms NuSeal.EncodedOriginalSearchClassicalNativeSolver.solverNo
#print axioms NuSeal.EncodedOriginalSearchClassicalNativeSolver.solverYes_of_success
#print axioms NuSeal.EncodedOriginalSearchClassicalNativeSolver.solver_no
