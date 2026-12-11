import Theoretical.Transfer.Encoded.EncodedOriginalSearchReceiver
import Theoretical.Transfer.FiniteFamilyResourceEnvelope
import Theoretical.Primitives.EncodedKEHybridAdmissionClass
import Theoretical.Transfer.Encoded.EncodedOriginalSearchSource

/-! One measured polynomial envelope admits every receiver hybrid and the
source-iO comparison for the direct search reduction. All witnesses are the
actual finite programs; no efficiency property of an arbitrary law is assumed. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalPayload hiding Bits

structure Instance (s m N outerRT outerST keyWidth responseWidth a capacity : Nat) where
  graph : Compiler.EvaluatorGraph s a m
  ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth
  search : EncodedOriginalSearchPublicT.Searcher graph N keyWidth
  source : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s
  correct : ot.Correct

namespace Instance
variable {s m N outerRT outerST keyWidth responseWidth a capacity : Nat}

def toOriginal (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    Instance s m N outerRT outerST keyWidth responseWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) :=
  hc ▸ ha ▸ data

def sourceTest (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity) : Test (Bits s) :=
  sourceIOTest (EncodedOriginalSearchRebuild.rebuild data.graph N keyWidth
    (data.ot.toOT data.correct) data.search.law)
    (PublicSourceReduction.test (ConcretePublicModel.verify data.graph N))

def receiverTest (hN : 16 ≤ N)
    (data : Instance s m N outerRT outerST keyWidth responseWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
    (j : Fin (CompiledPublicData.length data.graph N)) : Test (Bits keyWidth) :=
  ((EncodedOriginalSearchReduction.recipe hN data.graph
    (EncodedOriginalSearchSource.typedSourceIO hN data.source)).receiverExperiment
      (data.ot.toOT data.correct).first).challengeTest j
    (EncodedOriginalSearchPublicT.test data.graph N keyWidth data.search.law)

theorem length_toOriginal (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    CompiledPublicData.length (data.toOriginal hN ha hc).graph N = CompiledPublicData.length data.graph N := by
  subst a; subst capacity; rfl

theorem sourceTest_toOriginal (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    (data.toOriginal hN ha hc).sourceTest = data.sourceTest := by
  subst a; subst capacity; rfl

theorem receiverAdmission_toOriginal
    (data : Instance s m N outerRT outerST keyWidth responseWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)
    (seed : Fin a) (hseed : seed.val = 0) (bound : Monomial)
    (hresource : ∀ j : Fin (CompiledPublicData.length data.graph N),
      (EncodedOriginalSearchReceiver.compileTest data.graph N capacity seed data.ot data.search data.source j).measuredResource
        ≤ bound.eval N) :
    ∀ j, AllowedTest bound N keyWidth ((data.toOriginal hN ha hc).receiverTest hN j) := by
  subst a
  subst capacity
  have hseed' : seed = ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩ := Fin.ext hseed
  subst seed
  intro j
  refine ⟨EncodedOriginalSearchReceiver.compileTest data.graph N
    (SourcePaddingCircuit.originalCapacity N hN)
    ⟨0,SourceProgramSerialization.originalLength_pos N hN⟩ data.ot data.search data.source j,
    hresource j, ?_⟩
  intro challenge
  exact EncodedOriginalSearchReceiver.compileTest_law N hN data.graph data.ot data.search data.source
    data.correct j challenge
end Instance

section Family
variable {s m outerRT outerST keyWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (ot : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (search : ∀ N, EncodedOriginalSearchPublicT.Searcher (g N) N (keyWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (correct : ∀ N, (ot N).Correct)

def originalData (N : Nat) (hN : 16 ≤ N) :=
  (Instance.mk (g N) (ot N) (search N) (source N) (correct N)).toOriginal hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

variable (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth)
  (houterRT : PolynomiallyBounded outerRT)
  (hfirst : PolynomiallyBounded (fun N => (ot N).firstCircuit.gates))
  (hsearch : QuantumOracleBackend.PolynomialFamily search)
  (hsource : QuantumOracleBackend.PolynomialFamily source)

include hm hkey houterRT hfirst hsearch hsource in
theorem receiver_envelope :
    ∃ bound : Monomial, ∀ N (j : Fin (CompiledPublicData.length (g N) N)),
      (EncodedOriginalSearchReceiver.compileTest (g N) N
        (SourceProgramSerialization.sourceFamilyCapacity N) (SourceProgramSerialization.sourceFamilySeed N)
        (ot N) (search N) (source N) j).measuredResource ≤ bound.eval N := by
  let : ∀ N, Nonempty (Fin (CompiledPublicData.length (g N) N)) := fun N =>
    ⟨⟨0, by
      unfold CompiledPublicData.length KEWitnessEncoding.generatedWitnessLength KEWitnessEncoding.witnessLength
      omega⟩⟩
  apply FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun N => Fin (CompiledPublicData.length (g N) N))
  intro selected
  exact EncodedOriginalSearchReceiver.family_polynomial g ot search source
    hm hkey houterRT hfirst hsearch hsource selected

include hm hkey houterRT hfirst hsearch hsource in
/-- One fixed envelope, before the index, admits both actual migration tests. -/
theorem admissions_family :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      let data := originalData g ot search source correct N hN
      (∀ j, AllowedTest bound N (keyWidth N) (data.receiverTest hN j)) ∧
        AllowedTest bound N (s N) data.sourceTest := by
  obtain ⟨rb,hrb⟩ := receiver_envelope g ot search source hm hkey houterRT hfirst hsearch hsource
  obtain ⟨sb,hsb⟩ := EncodedOriginalSearchResources.sourceTest_polynomial
    g ot search hm hkey houterRT hfirst hsearch
  let bound := rb.add sb
  have hr (N : Nat) : rb.eval N ≤ bound.eval N := (Nat.le_add_right _ _).trans (rb.eval_add sb N)
  have hs (N : Nat) : sb.eval N ≤ bound.eval N := (Nat.le_add_left _ _).trans (rb.eval_add sb N)
  refine ⟨bound,fun N hN => ?_⟩
  dsimp only
  constructor
  · intro j
    apply AllowedTest.mono (hr N)
    exact Instance.receiverAdmission_toOriginal
      (Instance.mk (g N) (ot N) (search N) (source N) (correct N)) hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
      (SourceProgramSerialization.sourceFamilySeed N)
      (by simp [SourceProgramSerialization.sourceFamilySeed]) rb (hrb N) j
  · unfold originalData
    rw [Instance.sourceTest_toOriginal]
    exact ⟨EncodedOriginalSearchRebuild.compileTest (g N) N (keyWidth N) (ot N) (search N),
      (hsb N).trans (hs N), fun code => EncodedOriginalSearchRebuild.compileTest_law
        (g N) N (keyWidth N) (ot N) (search N) (correct N) code⟩
end Family
end NuSeal.EncodedOriginalSearchAdmissions

#print axioms NuSeal.EncodedOriginalSearchAdmissions.receiver_envelope
#print axioms NuSeal.EncodedOriginalSearchAdmissions.admissions_family
