import Theoretical.Primitives.OTSupportReductionSparse

/-! # Decision-preserving maps suffice; no witness algorithm is required

The receiver distinguisher computes only the matrix map. YES witness selection
below is classical proof data, never executed or supplied as advice to the
source solver. Thus the external gap reduction needs Karp YES/NO preservation,
not a polynomial-time SAT-witness-to-cover-witness transport algorithm.
-/
namespace NuSeal.OTSupportReduction

/-- Adapter from the ordinary existential YES conclusion of a Karp reduction. -/
noncomputable def SourceMapData.ofDecisionMap {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x)) : SourceMapData r k cap M := by
  classical
  exact {
    matrix := matrix
    witness := fun x _ => if h : Member x then Classical.choose (complete x h) else fun _ => 0
  }

/-- The certificate chooser proves completeness; it is not an algorithmic input. -/
theorem SourceMapData.ofDecisionMap_complete {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x)) :
    (SourceMapData.ofDecisionMap matrix complete).Complete := by
  intro x tape ht
  have hx : Member x := ⟨tape, ht⟩
  simp only [SourceMapData.ofDecisionMap, dite_eq_left hx]
  exact Classical.choose_spec (complete x hx)

/-- NO preservation is exactly the ordinary gap-map NO property. -/
theorem SourceMapData.ofDecisionMap_sound {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x))
    (sound : ∀ x, ¬ Member x → SourcePromise.No M (matrix x)) :
    (SourceMapData.ofDecisionMap matrix complete).Sound := sound

theorem SourceMapData.ofDecisionMap_binary {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x))
    (binary : ∀ x, BinaryMatrix (matrix x)) :
    (SourceMapData.ofDecisionMap matrix complete).Binary := binary

/-- Exact executed reduction: no witness selection or secret certificate occurs. -/
theorem SourceMapData.ofDecisionMap_reduce {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x))
    (f : GarblingCircuit.Bounded (1+r) k cap) :
    (SourceMapData.ofDecisionMap matrix complete).reduce f =
      fun key => matrix (supportInstance f key) := rfl

/-- A matrix-only Karp map therefore has the exact YES/NO interface needed by
all the already constructed receiver and menu experiments. Its runtime is the
runtime of `matrix`, with no extra witness-generation work. -/
theorem decisionMap_suffices {r k cap M : Nat}
    (matrix : Instance r k cap → SourceMatrix M)
    (complete : ∀ x, Member x → SourcePromise.Yes M (matrix x))
    (sound : ∀ x, ¬ Member x → SourcePromise.No M (matrix x))
    (binary : ∀ x, BinaryMatrix (matrix x)) :
    ∃ map : SourceMapData r k cap M,
      map.matrix = matrix ∧ map.Complete ∧ map.Sound ∧ map.Binary :=
  ⟨SourceMapData.ofDecisionMap matrix complete, rfl,
    SourceMapData.ofDecisionMap_complete matrix complete,
    SourceMapData.ofDecisionMap_sound matrix complete sound,
    SourceMapData.ofDecisionMap_binary matrix complete binary⟩

end NuSeal.OTSupportReduction
