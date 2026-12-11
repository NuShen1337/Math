import Theoretical.Transfer.NumberedGapSource

/-! Fixed-dimension incidence for a positive-order structured-numbered RegCSP.
An empty diagonal local constraint zeroes the entries without shrinking any
coordinate space. Thus dimensions depend only on order, degree, fixed alphabet
and fixed repetition count, never on local satisfiability or a runtime key. -/
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.Exploration.NumberedFixedCover
open ProjectionCover ProjectionGameRepetition RegularConstraintGame RegularEndpointGame
open HolensteinBridge.TotalSource

variable {α : Type} [Fintype α] [Nonempty α] [Complexity.NumEnc α]

/-- Full-size incidence, including the locally empty NO branch. -/
def cover (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order) (t : Nat) : BinaryCover := by
  classical
  exact
    let B := fromGame (NumberedGapSource.sourceRepeatedGame R t)
      (Nat.pow_pos (Nat.mul_pos hV R.graph.deg_pos))
      (Nat.pow_pos Fintype.card_pos)
      (Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
    { B with entry := fun r c =>
        if LocallySatisfiable (diagonalized (RegCSPNumberedAdapter.data R)) then B.entry r c else false }

theorem dimensions (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order) (t : Nat) :
    (cover R hV t).rows=(edgeCount R.graph.order R.graph.deg)^t *
      (SmallPartitionSystem.points ((Fintype.card α)^t) 128).card ∧
    (cover R hV t).columns=(R.graph.order*R.graph.deg)^t*(Fintype.card α)^t +
      (R.graph.order*R.graph.deg)^t*(Fintype.card α*Fintype.card α)^t ∧
    (cover R hV t).threshold=2*(R.graph.order*R.graph.deg)^t := by
  have h := fromGame_dimensions (NumberedGapSource.sourceRepeatedGame R t)
    (Nat.pow_pos (Nat.mul_pos hV R.graph.deg_pos))
    (Nat.pow_pos Fintype.card_pos)
    (Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  exact ⟨h.1,h.2.2.1,by simp only [cover,fromGame,two_mul]⟩

theorem rows_pos (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order) (t : Nat) :
    0<(cover R hV t).rows := by
  rw [(dimensions R hV t).1]
  apply Nat.mul_pos (Nat.pow_pos (RegCSPNumberedProbability.edgeCount_pos R hV))
  exact Finset.card_pos.mpr ⟨∅,SmallPartitionSystem.empty_mem_points _ _⟩

theorem yes (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order) (t : Nat)
    (hsat : R.Satisfiable) : (cover R hV t).Yes := by
  have hl := RegCSPNumberedAdapter.locally_satisfiable_of_satisfiable R hsat
  obtain ⟨F,hcard,hcov⟩ := NumberedGapSource.source_repeated_exact_cover R t hsat
  have h := fromGame_yes (NumberedGapSource.sourceRepeatedGame R t)
    (Nat.pow_pos (Nat.mul_pos hV R.graph.deg_pos))
    (Nat.pow_pos Fintype.card_pos)
    (Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)) F hcard hcov
  simpa only [cover,ite_eq_left hl] using h

theorem empty_local_no (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order) (t : Nat)
    (hl : ¬ LocallySatisfiable (diagonalized (RegCSPNumberedAdapter.data R))) :
    (cover R hV t).No := by
  intro U hU
  obtain ⟨c,_,hc⟩ := hU ⟨0,rows_pos R hV t⟩
  simp only [cover,ite_eq_right hl,Bool.false_eq_true] at hc

/-- One fixed repetition count handles all structured sources, without any
local-satisfiability premise and without changing output dimensions on NO. -/
theorem fixed_gap32 (gap : ℚ) (hgap : 0<gap) :
    ∃ t : Nat, 0<t ∧ ∀ (R : Complexity.RegCSP α)
      [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D] (hV : 0<R.graph.order),
      (R.Satisfiable → (cover R hV t).Yes) ∧
      (gap≤R.unsatVal → (cover R hV t).No) := by
  obtain ⟨t,ht,hgapCover⟩ := NumberedGapSource.fixed_source_exact_cover_gap32 (α := α) gap hgap
  refine ⟨t,ht,fun R _ _ hV => ⟨yes R hV t,?_⟩⟩
  intro hunsat
  by_cases hl : LocallySatisfiable (diagonalized (RegCSPNumberedAdapter.data R))
  · have h := fromGame_no (NumberedGapSource.sourceRepeatedGame R t)
      (Nat.pow_pos (Nat.mul_pos hV R.graph.deg_pos))
      (Nat.pow_pos Fintype.card_pos)
      (Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
      ((hgapCover R).2 hl hunsat)
    simpa only [cover,ite_eq_left hl] using h
  · exact empty_local_no R hV t hl

end NuSeal.Exploration.NumberedFixedCover
#print axioms NuSeal.Exploration.NumberedFixedCover.fixed_gap32
#print axioms NuSeal.Exploration.NumberedFixedCover.dimensions
