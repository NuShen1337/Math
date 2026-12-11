import Theoretical.Source.HolensteinBridgeRepetition
import Theoretical.Source.RegCSPNumberedProbability
import Theoretical.Source.HolensteinBridgeTotalSource

/-! The checked upstream RegCSP input reaches the actual repetition theorem,
then the balanced exact-YES / factor-32 ordinary-cover-NO construction.
The alphabet and rational base gap fix the repetition count before the input.
Nonempty edge experiments and locally satisfiable diagonal repair remain
explicit source-side branches; neither is hidden in a probability convention. -/
noncomputable section
namespace NuSeal.Exploration.NumberedGapSource
open ProjectionListRounding ProjectionGameRepetition ProjectionGameProbability
open RegularConstraintGame RegularEndpointGame
open HolensteinBridge

variable {α : Type} [Fintype α] [Nonempty α] [Complexity.NumEnc α]

/-- Concrete repeated game from the actual checked RegCSP datatype. -/
def sourceRepeatedGame (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (t : Nat) :
    ProjectionCover.Game ((R.graph.order*R.graph.deg)^t) ((R.graph.order*R.graph.deg)^t)
      ((Fintype.card α)^t) ((Fintype.card α*Fintype.card α)^t)
      ((edgeCount R.graph.order R.graph.deg)^t) :=
  repeated (game (diagonalized (RegCSPNumberedAdapter.data R)) Fintype.card_pos) t

theorem source_repeated_balanced (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (t : Nat) :
    ProjectionCover.Balanced (sourceRepeatedGame R t) ((2*R.graph.deg)^t) :=
  repeat_balanced _ t (RegCSPNumberedAdapter.game_balanced R Fintype.card_pos)

/-- Every YES assignment gives exact coverage with one column per question
on each side. Disjointness survives all repetitions, without a gap premise. -/
theorem source_repeated_exact_cover (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (t : Nat)
    (hsat : R.Satisfiable) :
    ∃ F : Finset (ProjectionCover.Column
      ((R.graph.order*R.graph.deg)^t) ((R.graph.order*R.graph.deg)^t)
      ((Fintype.card α)^t) ((Fintype.card α*Fintype.card α)^t)),
      F.card=(R.graph.order*R.graph.deg)^t+(R.graph.order*R.graph.deg)^t ∧
      ∀ e s, ∃! c, c∈F ∧ ProjectionCover.incidence (sourceRepeatedGame R t) e s c=true := by
  obtain ⟨left,right,hcomplete⟩ :=
    RegCSPNumberedAdapter.game_complete_of_satisfiable R Fintype.card_pos hsat
  let l := repeatedLabel (t := t) left
  let r := repeatedLabel (t := t) right
  refine ⟨ProjectionCover.chosenColumns l r,ProjectionCover.chosenColumns_card l r,?_⟩
  exact ProjectionCover.chosenColumns_exact _ l r (repeat_complete _ t left right hcomplete)

/-- Actual rational upstream unsatVal feeds the true OAI repeated-game bound. -/
theorem fixed_source_repeated_soundness (gap : ℚ) (hgap : 0<gap) :
    ∃ t : Nat, 0<t ∧ ∀ R : Complexity.RegCSP α,
      ∀ [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D],
      0<R.graph.order → LocallySatisfiable (diagonalized (RegCSPNumberedAdapter.data R)) →
      gap≤R.unsatVal →
      ∀ (left : Fin ((R.graph.order*R.graph.deg)^t) → Fin ((Fintype.card α)^t))
        (right : Fin ((R.graph.order*R.graph.deg)^t) → Fin ((Fintype.card α*Fintype.card α)^t)),
      32768*(satisfiedEdges (sourceRepeatedGame R t).left (sourceRepeatedGame R t).right
        (sourceRepeatedGame R t).project left right).card <
          (edgeCount R.graph.order R.graph.deg)^t := by
  have hg : (0 : ℝ)<(gap : ℝ) := by exact_mod_cast hgap
  obtain ⟨t,ht,hsound⟩ := fixed_regular_repeated_soundness
    (Fintype.card α) Fintype.card_pos (gap : ℝ) hg
  refine ⟨t,ht,?_⟩
  intro R _ _ hV hloc hunsat left right
  exact hsound R.graph.order R.graph.deg (RegCSPNumberedAdapter.data R)
    (RegCSPNumberedProbability.edgeCount_pos R hV) hloc
    (RegCSPNumberedProbability.constraint_fraction_bound R hV gap hunsat) left right

/-- Fixed alphabet and fixed positive source gap yield exact YES covers and
strict factor-32 NO covers for every admissible actual upstream source input. -/
theorem fixed_source_exact_cover_gap32 (gap : ℚ) (hgap : 0<gap) :
    ∃ t : Nat, 0<t ∧ ∀ R : Complexity.RegCSP α,
      ∀ [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D],
      (R.Satisfiable → ∃ F : Finset (ProjectionCover.Column
        ((R.graph.order*R.graph.deg)^t) ((R.graph.order*R.graph.deg)^t)
        ((Fintype.card α)^t) ((Fintype.card α*Fintype.card α)^t)),
        F.card=(R.graph.order*R.graph.deg)^t+(R.graph.order*R.graph.deg)^t ∧
        ∀ e s, ∃! c, c∈F ∧ ProjectionCover.incidence (sourceRepeatedGame R t) e s c=true) ∧
      (LocallySatisfiable (diagonalized (RegCSPNumberedAdapter.data R)) →
        gap≤R.unsatVal → ∀ F : Finset (ProjectionCover.Column
          ((R.graph.order*R.graph.deg)^t) ((R.graph.order*R.graph.deg)^t)
          ((Fintype.card α)^t) ((Fintype.card α*Fintype.card α)^t)),
        (∀ e, ProjectionCover.CoversEdge (sourceRepeatedGame R t) 128 e F) →
        32*((R.graph.order*R.graph.deg)^t+(R.graph.order*R.graph.deg)^t)<F.card) := by
  obtain ⟨t,ht,hsound⟩ := fixed_source_repeated_soundness (α := α) gap hgap
  refine ⟨t,ht,fun R _ _ => ⟨source_repeated_exact_cover R t,?_⟩⟩
  intro hloc hunsat F hcover
  have hV := source_order_pos_of_positive_gap R gap hgap hunsat
  exact ProjectionCover.low_value_cover_gap32 (sourceRepeatedGame R t)
    (source_repeated_balanced R t)
    ⟨0,Nat.pow_pos Fintype.card_pos⟩
    ⟨0,Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)⟩
    (hsound R hV hloc hunsat) F hcover

end NuSeal.Exploration.NumberedGapSource

#print axioms NuSeal.Exploration.NumberedGapSource.source_repeated_exact_cover
#print axioms NuSeal.Exploration.NumberedGapSource.fixed_source_repeated_soundness
#print axioms NuSeal.Exploration.NumberedGapSource.fixed_source_exact_cover_gap32
