import Theoretical.Transfer.ProjectionGameProbability

/-! # Quantitative base-game value bridge

A real fractional CSP gap becomes an upper bound on every deterministic
strategy in the repaired ordinary question game. The proof uses the already
verified occurrence counts and exact pushforward probability, not an assumed
scalar game value or a distribution surrogate.
-/
noncomputable section
namespace NuSeal.Exploration.RegularConstraintValue
open RegularConstraintGame RegularEndpointGame ProjectionCover ProjectionListRounding ProjectionGameProbability

/-- A CSP gap loses at most a factor of two under the actual balanced-game
construction. The bound applies to arbitrary two-prover strategies. -/
theorem game_fraction_le {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hE : 0<edgeCount V D) (hloc : LocallySatisfiable g) (gap : ℝ)
    (hconstraint : ∀ label : Fin V → Fin A,
      ((constraintSatisfied g label).card : ℝ)≤(1-gap)*(V*D : Nat))
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A)) :
    ((satisfiedEdges (game g hA).left (game g hA).right (game g hA).project left right).card : ℝ)/
      (edgeCount V D : ℝ)≤1-gap/2 := by
  let : Nonempty (Fin A) := ⟨⟨0,hA⟩⟩
  obtain ⟨best,_,hbest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin V → Fin A))
    (fun label => (constraintSatisfied g label).card) Finset.univ_nonempty
  let B := (constraintSatisfied g best).card
  have hb : ∀ label : Fin V → Fin A, (constraintSatisfied g label).card≤B :=
    fun label => hbest label (Finset.mem_univ label)
  have hc := game_sound_count g hA hloc hb left right
  have hcr : ((satisfiedEdges (game g hA).left (game g hA).right
      (game g hA).project left right).card : ℝ)≤(D : ℝ)*((V*D : Nat)+(B : ℝ)) := by
    exact_mod_cast hc
  have hbReal : (B : ℝ)≤(1-gap)*(V*D : Nat) := hconstraint best
  have hdBound := mul_le_mul_of_nonneg_left hbReal (Nat.cast_nonneg D : (0 : ℝ)≤D)
  have heq : (edgeCount V D : ℝ)=2*(D : ℝ)*(V*D : Nat) := by
    unfold edgeCount
    push_cast
    ring
  apply (div_le_iff₀ (by exact_mod_cast hE : (0 : ℝ)<edgeCount V D)).mpr
  rw [heq]
  nlinarith

/-- Exact ordinary-game probability bound after the self-loop repair.
Question pairs are sampled with their true occurrence multiplicities. -/
theorem question_probability_le {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hE : 0<edgeCount V D) (hloc : LocallySatisfiable (diagonalized g)) (gap : ℝ)
    (hconstraint : ∀ label : Fin V → Fin A,
      ((constraintSatisfied g label).card : ℝ)≤(1-gap)*(V*D : Nat))
    (left : Fin (V*D) → Fin A) (right : Fin (V*D) → Fin (A*A)) :
    (questionLaw (game (diagonalized g) hA) hE).prob
      (fun z => questionProject g hA z.1 z.2 (right z.2)=left z.1)≤1-gap/2 := by
  rw [regular_question_acceptance g hA hE hloc]
  apply game_fraction_le (diagonalized g) hA hE hloc gap
  intro label
  simpa only [diagonalized_satisfied] using hconstraint label

end NuSeal.Exploration.RegularConstraintValue

#print axioms NuSeal.Exploration.RegularConstraintValue.game_fraction_le
#print axioms NuSeal.Exploration.RegularConstraintValue.question_probability_le
