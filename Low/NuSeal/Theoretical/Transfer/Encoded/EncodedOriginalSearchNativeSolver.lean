import Theoretical.Transfer.Encoded.EncodedOriginalSearchEventual
import Theoretical.Primitives.EncodedOTSupportMenuSource

/-! The support-menu source machine is precisely the direct-search complete
program. Its negative-answer soundness comes from the final NAND matrix check,
for every searcher and every source law, with no source hardness assumption. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedOriginalSearchNativeSolver
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalSearchAdmissions EncodedOTSupportMenu

noncomputable local instance extraFintype {s a m N : Nat}
    {g : Compiler.EvaluatorGraph s a m} : Fintype (InnerMatrixScheme.Generated.Extra g N) := inferInstance

@[simp] theorem readAnswer_isSome {N : Nat} (hN : 16 ≤ N)
    (packet : Bits (answerWidth N hN+1)) :
    (EncodedOriginalSearchComplete.readAnswer hN packet).isSome = flag packet := by
  simp only [EncodedOriginalSearchComplete.readAnswer, Option.isSome_map,
    FinalRecoveryCircuit.packetDecode, FinalRecoveryCircuit.present, flag]
  split <;> simp_all

theorem solverNo {N : Nat} (hN : 16 ≤ N) {s m outerRT outerST keyWidth responseWidth : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
    (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)
    (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s))
    (correct : ot.Correct) (R : Nat) :
    SolverNo hN (EncodedOriginalSearchComplete.compile hN g ot search source R) := by
  intro a hno
  have hlaw := EncodedOriginalSearchComplete.compile_returned_law hN g ot search source correct R a
    (fun out => out.isSome = true)
  rw [show ((EncodedOriginalSearchComplete.compile hN g ot search source R).law
      (EncodedOriginalRecoveryTrials.matrixBits a)).testAcceptance flag =
      ((EncodedOriginalSearchTrials.law hN g ot search source correct a).iid R).prob
        (fun trials => (FinalSourceMatrixTM2.returnedOriginal hN g a trials).isSome = true) by
    simp only [readAnswer_isSome, testAcceptance] at hlaw ⊢
    exact hlaw]
  have hz : ∀ w, FiniteMain.verifyAnswer hN a w = false := by
    intro w
    exact SourcePromise.generated_no_finalSourceCheck N hN (by decide)
      (SourcePaddingCircuit.matrix a) hno (by omega) (SourcePaddingCircuit.matrix_binary a) w
  have hnone : ∀ trials : Fin R → EncodedOriginalSearchTrials.Trial (keyWidth := keyWidth) hN g,
      FinalSourceMatrixTM2.returnedOriginal hN g a trials = none := by
    intro trials
    rw [FinalSourceMatrixTM2.returnedOriginal_eq]
    exact FiniteMain.sourceResult_no_false_positive hN g a hz trials
  simp only [hnone, Option.isSome_none, Bool.false_eq_true]
  simp [FiniteRealLaw.prob, FiniteRealLaw.expect, FiniteRealLaw.indicator]

theorem solverYes_of_success {N : Nat} (hN : 16 ≤ N)
    (solve : QuantumOracleBackend.Primitive (matrixWidth N) (answerWidth N hN+1))
    (hsuccess : ∀ a : SourcePaddingCircuit.originalInstance N,
      (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
      (2/3 : ℝ) < (solve.law (EncodedOriginalSearchTrials.matrixBits a)).prob
        (fun packet => (EncodedOriginalSearchComplete.readAnswer hN packet).isSome = true)) :
    SolverYes hN solve := by
  intro a hyes
  have h := hsuccess a (sourcePromise_yes_originalVerify hN a hyes)
  simp only [readAnswer_isSome, testAcceptance] at h ⊢
  exact le_of_lt h

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchPublicT.Searcher (g N) N (keyWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (correct : ∀ N, (ot N).Correct) (Ce de : Nat)

def solver (N : Nat) (hN : 16 ≤ N) :
    QuantumOracleBackend.Primitive (matrixWidth N) (answerWidth N hN+1) :=
  let data := originalData g ot search source correct N hN
  EncodedOriginalSearchComplete.compile hN data.graph data.ot data.search data.source
    (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
      (inverseThreshold Ce de N))

def successIndices : Set Nat :=
  {N | ∃ hlegal : ActualRoleLegalIndex N,
    (inverseThreshold Ce de N : ℝ) ≤
      EncodedOriginalSearchEventual.successAt g ot search source correct N hlegal.1}

theorem solver_no (N : Nat) (hN : 16 ≤ N) :
    SolverNo hN (solver g ot search source correct Ce de N hN) := by
  unfold solver
  let data := originalData g ot search source correct N hN
  exact solverNo hN data.graph data.ot data.search data.source data.correct _
end Family
end NuSeal.EncodedOriginalSearchNativeSolver

#print axioms NuSeal.EncodedOriginalSearchNativeSolver.solverNo
#print axioms NuSeal.EncodedOriginalSearchNativeSolver.solverYes_of_success
#print axioms NuSeal.EncodedOriginalSearchNativeSolver.solver_no
