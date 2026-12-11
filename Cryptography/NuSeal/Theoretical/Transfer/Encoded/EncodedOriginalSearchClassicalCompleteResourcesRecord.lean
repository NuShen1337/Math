import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalCompleteResources
import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalAdmissions

/-! The same concrete program/resource witness under the shared original-data
transport record. Equality transport preserves every actual gate and bit. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalCompleteResources
open EncodedOracleDAG WrapperResources EncodedOriginalRecoveryResources
open EncodedOriginalSearchClassicalAdmissions

theorem compile_toOriginal
    {s m N outerRT outerST keyWidth responseWidth a capacity : Nat}
    (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN)
    (hd : UniversalNand.descriptionBits (a+2) capacity = SourcePaddingCircuit.originalDescriptorLength N hN)
    (R : Nat) :
    EncodedOriginalSearchClassicalPrograms.compileComplete hN (data.toOriginal hN ha hc).graph
      (data.toOriginal hN ha hc).ot (data.toOriginal hN ha hc).search
      (data.toOriginal hN ha hc).source R =
    EncodedOriginalSearchClassicalPrograms.compileComplete hN (castGraph ha data.graph) data.ot
      (castSearcher ha data.search) (castPrimitiveInput hd data.source) R := by
  subst a
  subst capacity
  rfl

section Family
variable {s m keyWidth outerRT outerST responseWidth : Nat → Nat}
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

include hm hkey houterRT hfirst hsearch hsource in
theorem original_program_polynomial_envelope (Ce de : Nat) (hCe : 0<Ce) :
    ∃ bound : Monomial, ∀ N (hN : 16≤N),
      let data := originalData g ot search source correct N hN
      (EncodedOriginalSearchClassicalPrograms.compileComplete hN data.graph data.ot data.search data.source
        (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
          (inverseThreshold Ce de N))).measuredResource ≤ bound.eval N := by
  obtain ⟨bound,hbound⟩ := actual_program_polynomial_envelope
    g ot search source hm hkey houterRT hfirst hsearch hsource Ce de hCe
  refine ⟨bound,fun N hN => ?_⟩
  dsimp only [originalData]
  rw [compile_toOriginal _ hN _ _ (descriptorEq N hN)]
  exact hbound N hN

end Family
end NuSeal.EncodedOriginalSearchClassicalCompleteResources

#print axioms NuSeal.EncodedOriginalSearchClassicalCompleteResources.original_program_polynomial_envelope
