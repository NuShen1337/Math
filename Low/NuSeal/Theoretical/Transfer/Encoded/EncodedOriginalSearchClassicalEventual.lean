import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalAdmissions
import Theoretical.Transfer.Encoded.EncodedOriginalSearchMain
import Theoretical.Transfer.AsymptoticBudgets

/-! Eventual classical direct-search recovery from the original two primitive comparison
bounds. The whole receiver/source admissions are derived, and the only loss is
Lw*rhoR + deltaIO. No decoder event or target/source hardness premise appears. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalEventual
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
open EncodedOriginalSearchClassicalAdmissions

structure BeforeTransport {s m N outerRT outerST keyWidth responseWidth a capacity : Nat}
    (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (bound : Monomial) (rho delta : ℝ) : Prop where
  receiver : KernelComparison (AllowedTest bound N keyWidth) rho
    ((uniform (Bits outerRT)).map ((data.ot.toOT data.correct).first false))
    ((uniform (Bits outerRT)).map ((data.ot.toOT data.correct).first true))
  sourceIO : SourceIOBound (SourcePaddingCircuit.run (ell := a) (gates := capacity))
    SourcePaddingCircuit.size (fun code => data.source.law code.serialize.bits)
    (AllowedTest bound N s) delta
  sourceCorrect : SourceIOCorrect (SourcePaddingCircuit.run (ell := a) (gates := capacity))
    (fun code => data.source.law code.serialize.bits) (CompiledSourceRecovery.execute data.graph)

structure PrimitiveSecurity {s m N outerRT outerST keyWidth responseWidth : Nat}
    (hN : 16 ≤ N)
    (data : Instance s m N outerRT outerST keyWidth responseWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
    (bound : Monomial) (rho delta : ℝ) : Prop where
  receiver : KernelComparison (AllowedTest bound N keyWidth) rho
    ((uniform (Bits outerRT)).map ((data.ot.toOT data.correct).first false))
    ((uniform (Bits outerRT)).map ((data.ot.toOT data.correct).first true))
  sourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
    (SourcePaddingCircuit.originalCompiler N hN).size
    (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source)) (AllowedTest bound N s) delta
  sourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
    (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source)) (CompiledSourceRecovery.execute data.graph)

theorem toOriginal_security {s m N outerRT outerST keyWidth responseWidth a capacity : Nat}
    (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)
    (bound : Monomial) (rho delta : ℝ) (h : BeforeTransport data bound rho delta) :
    PrimitiveSecurity hN (data.toOriginal hN ha hc) bound rho delta := by
  subst a
  subst capacity
  have hlaw : EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source) =
      (fun code => data.source.law code.serialize.bits) := by
    funext code
    exact QuantumOracleBackend.fromClassical_law data.source code.serialize.bits
  constructor
  · exact h.receiver
  · change SourceIOBound SourcePaddingCircuit.run SourcePaddingCircuit.size
      (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
      (AllowedTest bound N s) delta
    rw [hlaw]
    exact h.sourceIO
  · change SourceIOCorrect SourcePaddingCircuit.run
      (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
      (CompiledSourceRecovery.execute data.graph)
    rw [hlaw]
    exact h.sourceCorrect

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchClassicalPrograms.Searcher (g N) N (keyWidth N))
  (source : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (correct : ∀ N, (ot N).Correct)
  (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (hsource : ClassicalOracleBackend.PolynomialFamily source)
  (Ce de : Nat) (hCe : 0 < Ce)

def successAt (N : Nat) (hN : 16 ≤ N) : ℝ :=
  let data := originalData g ot search source correct N hN
  EncodedOriginalSearchReduction.success hN data.graph
    (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source)) (data.ot.toOT data.correct).first (QuantumOracleBackend.fromClassical data.search).law

include hm hkey houterRT hfirst hsearch hsource hCe in
theorem actual_program_eventually_returns_checked_answer :
    ∃ bound : Monomial, ∀ rho delta : Nat → ℝ,
    Negligible rho → Negligible delta → ∃ N0, ∃ h0 : 16 ≤ N0,
    ∀ N (hN0 : N0 ≤ N), let hN := h0.trans hN0
    let data := originalData g ot search source correct N hN
    PrimitiveSecurity hN data bound (rho N) (delta N) →
    (inverseThreshold Ce de N : ℝ) ≤ successAt g ot search source correct N hN →
    ∀ a : SourcePaddingCircuit.originalInstance N,
    (∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) →
    2/3 < ((EncodedOriginalSearchClassicalPrograms.compileComplete hN data.graph data.ot data.search data.source
      (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold Ce de N))).law (EncodedOriginalSearchTrials.matrixBits a)).prob
      (fun packet => (EncodedOriginalSearchComplete.readAnswer hN packet).isSome = true) := by
  obtain ⟨bound,hadmit⟩ := admissions_family g ot search source correct hm hkey houterRT hfirst hsearch hsource
  refine ⟨bound,fun rho delta hr hd => ?_⟩
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  obtain ⟨cutoff,hsmall⟩ := AsymptoticBudgets.eventually_migration_small
    (AsymptoticBudgets.migrationLoss_negligible
      (fun N => CompiledPublicData.length (g N) N) hL rho delta hr hd) Ce de hCe
  refine ⟨max 16 cutoff, le_max_left _ _,fun N hN0 => ?_⟩
  dsimp only
  intro hsec hsearch a hyes
  let hN : 16 ≤ N := (le_max_left 16 cutoff).trans hN0
  let data := originalData g ot search source correct N hN
  have hlength := Instance.length_toOriginal
    (Instance.mk (g N) (ot N) (search N) (source N) (correct N)) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
  have hloss : (CompiledPublicData.length data.graph N : ℝ)*rho N + delta N ≤
      (inverseThreshold Ce de N : ℝ)/4 := by
    have h := hsmall N ((le_max_right 16 cutoff).trans hN0)
    rw [← hlength] at h
    exact h
  rw [EncodedOriginalSearchClassicalPrograms.compileComplete_law_eq hN data.graph data.ot
    data.search data.source data.correct]
  exact EncodedOriginalSearchMain.actual_program_returns_checked_answer hN data.graph data.ot
    (QuantumOracleBackend.fromClassical data.search) (QuantumOracleBackend.fromClassical data.source) data.correct (AllowedTest bound N (keyWidth N)) (AllowedTest bound N (s N))
    (rho N) (delta N) hsec.receiver hsec.sourceIO hsec.sourceCorrect
    (hadmit N hN).1 (hadmit N hN).2 (inverseThreshold Ce de N)
    (inverseThreshold_pos Ce de N hCe) hsearch hloss a hyes
end Family
end NuSeal.EncodedOriginalSearchClassicalEventual

#print axioms NuSeal.EncodedOriginalSearchClassicalEventual.toOriginal_security
#print axioms NuSeal.EncodedOriginalSearchClassicalEventual.actual_program_eventually_returns_checked_answer
