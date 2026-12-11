import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalNativeSolver
import Theoretical.Primitives.EncodedClassicalOriginalNativeOTSecurity
import Theoretical.Transfer.Classical.EncodedClassicalOriginalConditionalMenu
import Theoretical.Transfer.Encoded.EncodedOriginalNativeEvaluator
import Theoretical.Transfer.Classical.EncodedClassicalOriginalNativeIOBounds
import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalCompleteResourcesRecord

/-! Original average short-witness search hardness from native classical iO/strong OT.
The source is the actual native Obf after checked framing; its evaluator is the
same actual native evaluator. The support menu uses that same native OT family.
Only the external PCP/Karp NAND decision maps and public native capacity choices
remain explicit. There is no source/search hardness or wrapper efficiency axiom. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalNative
open EncodedOracleDAG FiniteRealLaw WrapperResources UniversalNand
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedClassicalOriginalNativeOTSecurity EncodedClassicalOriginalAdmission
open EncodedOriginalSearchClassicalAdmissions EncodedOriginalSearchClassicalEventual

variable (ot : OTFamily) (io : IOFamily) (evaluator : EvaluatorFamily io)
  (sourceRole outerRole : Nat → Nat)
  (sourceInputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ io.nativeInputs (sourceRole N))
  (sourceGateFits : ∀ N, 3+SourceProgramSerialization.sourceFamilyCapacity N ≤ io.nativeGates (sourceRole N))
  (search : ∀ N, EncodedOriginalSearchClassicalPrograms.Searcher
    (evaluator.sourceGraph sourceRole sourceInputFits N) N (ot.keyWidth (outerRole N)))

def sourceAlgorithms := io.sourceProgram sourceRole SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits

def successIndices (Ce de : Nat) : Set Nat :=
  EncodedOriginalSearchClassicalNativeSolver.successIndices (evaluator.sourceGraph sourceRole sourceInputFits)
    (fun N => ot.programs (outerRole N)) search
    (sourceAlgorithms io sourceRole sourceInputFits sourceGateFits)
    (fun N => ot.correct (outerRole N)) Ce de

variable (hsourceRole : PolynomiallyBounded sourceRole) (houterRole : PolynomiallyBounded outerRole)
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (roleCutoff : Nat)
  (hroles : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ sourceRole N ∧ N ≤ outerRole N)
  (hOT : NativeSecurity ot outerRole outerRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn io sourceRole) (hPerfect : evaluator.Perfect)
  (Ce de : Nat) (hCe : 0 < Ce)
  (C d D cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d) (hD : 1 ≤ D)
  (houterUpper : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → outerRole N ≤ N^D)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)

include hsourceRole houterRole hsearch hroles hOT hsourceSecurity hPerfect
  hCe hC hdMenu hD houterUpper hcomplete hsound hreduce in
/-- For every fixed inverse-polynomial threshold, only finitely many legal
original parameters have that average probability of returning a valid short
witness. This is the classical-security T4 conclusion, independent of T2. -/
theorem legal_average_search_indices_finite :
    (successIndices ot io evaluator sourceRole outerRole sourceInputFits sourceGateFits search Ce de).Finite := by
  let g := evaluator.sourceGraph sourceRole sourceInputFits
  let outer := fun N => ot.programs (outerRole N)
  let source := sourceAlgorithms io sourceRole sourceInputFits sourceGateFits
  let correct := fun N => ot.correct (outerRole N)
  have hm := evaluator.sourceGraph_polynomial sourceRole hsourceRole sourceInputFits
  have hkey := polynomiallyBounded_comp ot.keyWidth_poly houterRole
  have hrt := polynomiallyBounded_comp ot.receiverTape_poly houterRole
  have hfirst := polynomiallyBounded_comp ot.firstGates_poly houterRole
  have hsource := io.sourceProgram_polynomialFamily sourceRole hsourceRole
    SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits
  obtain ⟨bound,heventual⟩ := actual_program_eventually_returns_checked_answer
    g outer search source correct hm hkey hrt hfirst hsearch hsource Ce de hCe
  obtain ⟨programBound,hresource⟩ :=
    EncodedOriginalSearchClassicalCompleteResources.original_program_polynomial_envelope
      g outer search source correct hm hkey hrt hfirst hsearch hsource Ce de hCe
  obtain ⟨rho,hrho,hreceiver⟩ := EncodedClassicalOriginalNativeOTRoles.receiver_from_native_security ot bound outerRole roleCutoff
    (fun N hlegal hlarge => (hroles N hlegal hlarge).2) hOT.receiver_outer
  obtain ⟨delta,hdelta,hio⟩ := EncodedClassicalOriginalNativeIOBounds.source_security io sourceRole
    SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits bound roleCutoff
    (fun N hlegal hlarge => (hroles N hlegal hlarge).1) hsourceSecurity
  obtain ⟨N0,h0,hmain⟩ := heventual rho delta hrho hdelta
  let solve := EncodedOriginalSearchClassicalNativeSolver.solver g outer search source correct Ce de
  let tail : Set Nat := {N | N ∈ successIndices ot io evaluator sourceRole outerRole
    sourceInputFits sourceGateFits search Ce de ∧ max N0 roleCutoff ≤ N}
  have hyes : ∀ N (hN : 16 ≤ N), N ∈ tail → EncodedOTSupportMenu.SolverYes hN (QuantumOracleBackend.fromClassical (solve N hN)) := by
    intro N hN hgood
    obtain ⟨hlegal,hsuccess⟩ := hgood.1
    have hlarge : roleCutoff ≤ N := (le_max_right N0 roleCutoff).trans hgood.2
    let raw := Instance.mk (g N) (outer N) (search N) (source N) (correct N)
    have hsec : PrimitiveSecurity hN (originalData g outer search source correct N hN)
        bound (rho N) (delta N) := by
      apply toOriginal_security raw hN
        (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
        (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
        bound (rho N) (delta N)
      constructor
      · exact hreceiver N hlegal hlarge
      · simpa only [raw,source,sourceAlgorithms,QuantumOracleBackend.fromClassical_law]
          using hio N hlegal hlarge
      · simpa only [raw,source,sourceAlgorithms,QuantumOracleBackend.fromClassical_law]
          using evaluator.source_correct sourceRole sourceInputFits sourceGateFits hPerfect N
    apply EncodedOriginalSearchClassicalNativeSolver.solverYes_of_success hN (solve N hN)
    intro a ha
    exact hmain N ((le_max_left N0 roleCutoff).trans hgood.2) hsec hsuccess a ha
  have hdyadic : ∀ N ∈ tail, ∃ e, N = 2^e := by
    intro N hN
    obtain ⟨hlegal,_⟩ := hN.1
    exact hlegal.2
  obtain ⟨supportBound,supportRho,_,hsupportRho,_,hsender,hdecoder,hsupportReceiver⟩ := hOT.native_support
  have htail : tail.Finite :=
    EncodedClassicalOriginalConditionalMenu.actualRole_sparse_source_exclusion_native
      C d D roleCutoff cutoff Ag kg jg hC hdMenu hD outerRole tail
      (fun N hlegal hlarge => ⟨(hroles N hlegal hlarge).2,houterUpper N hlegal hlarge⟩)
      ot.receiverTape ot.keyWidth (fun lam => (ot.programs lam).firstCircuit.gates)
      (fun lam => Bits (ot.senderTape lam)) (fun lam => Bits (ot.responseWidth lam))
      ot.image (allowedDet ot supportBound) supportRho
      (fun lam hprotected _ => hsender lam hprotected) hsupportRho hdecoder
      reduce hcomplete hsound ot.keyWidth_poly hreduce solve ⟨programBound,hresource⟩
      (fun N hN => EncodedOriginalSearchClassicalNativeSolver.solver_no g outer search source correct Ce de N hN)
      hyes hdyadic hsupportReceiver
  apply ((Set.finite_Iio (max N0 roleCutoff)).union htail).subset
  intro N hgood
  by_cases hsmall : N < max N0 roleCutoff
  · exact Or.inl hsmall
  · exact Or.inr ⟨hgood,Nat.le_of_not_gt hsmall⟩

end NuSeal.EncodedOriginalSearchClassicalNative

#print axioms NuSeal.EncodedOriginalSearchClassicalNative.sourceAlgorithms
#print axioms NuSeal.EncodedOriginalSearchClassicalNative.successIndices
#print axioms NuSeal.EncodedOriginalSearchClassicalNative.legal_average_search_indices_finite
