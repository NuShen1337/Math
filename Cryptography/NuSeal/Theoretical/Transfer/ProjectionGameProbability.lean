import Theoretical.Transfer.RegularEndpointGame
import Theoretical.Transfer.ProjectionGameRepetition
import Theoretical.Probability.FiniteVariation

/-! # Exact occurrence/question probability bridge

The game law is the pushforward of the uniform distribution on all edge
occurrences. Duplicate question pairs retain their correct multiplicity. The
repeated law is proved equal to the independent product of this full law,
then encoded coordinatewise; no independence or distribution premise is added.
-/
noncomputable section
namespace NuSeal.Exploration.ProjectionGameProbability
open scoped BigOperators
open ProjectionCover ProjectionListRounding ProjectionGameRepetition

noncomputable def edgeLaw (E : Nat) (hE : 0<E) : FiniteRealLaw (Fin E) := by
  letI : Nonempty (Fin E) := ⟨⟨0,hE⟩⟩
  exact FiniteRealLaw.uniform (Fin E)

theorem edgeLaw_prob_count (E : Nat) (hE : 0<E) (P : Fin E → Prop) [DecidablePred P] :
    (edgeLaw E hE).prob P = ((Finset.univ.filter P).card : ℝ)/(E : ℝ) := by
  classical
  simp only [edgeLaw,FiniteRealLaw.prob,FiniteRealLaw.expect,FiniteRealLaw.uniform,
    FiniteRealLaw.indicator,Fintype.card_fin,mul_ite,mul_one,mul_zero,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

noncomputable def questionLaw {q m n E : Nat} (g : Game q q m n E) (hE : 0<E) :
    FiniteRealLaw (Fin q × Fin q) :=
  (edgeLaw E hE).map (fun e => (g.left e,g.right e))

theorem questionLaw_weight {q m n E : Nat} (g : Game q q m n E) (hE : 0<E)
    (questions : Fin q × Fin q) :
    (questionLaw g hE).weight questions=
      ((Finset.univ.filter (fun e => (g.left e,g.right e)=questions)).card : ℝ)/(E : ℝ) := by
  rw [questionLaw,FiniteRealLaw.map_weight_prob]
  exact edgeLaw_prob_count E hE _

/-- Any actual endpoint presentation gets exactly the original occurrence
acceptance count, divided by the total number of occurrences. -/
theorem question_acceptance_eq_count {q m n E : Nat} (g : Game q q m n E) (hE : 0<E)
    (project : Fin q → Fin q → Fin n → Fin m)
    (hproject : ∀ e a, project (g.left e) (g.right e) a=g.project e a)
    (labelL : Fin q → Fin m) (labelR : Fin q → Fin n) :
    (questionLaw g hE).prob (fun z => project z.1 z.2 (labelR z.2)=labelL z.1)=
      ((satisfiedEdges g.left g.right g.project labelL labelR).card : ℝ)/(E : ℝ) := by
  rw [questionLaw,FiniteRealLaw.prob_map,edgeLaw_prob_count]
  simp only [hproject,satisfiedEdges]

/-- The repaired regular-CSP game supplies a concrete endpoint presentation. -/
theorem regular_question_acceptance {V D A : Nat} (g : RegularConstraintGame.Data V D A)
    (hA : 0<A) (hE : 0<RegularConstraintGame.edgeCount V D)
    (hloc : RegularConstraintGame.LocallySatisfiable (RegularEndpointGame.diagonalized g))
    (labelL : Fin (V*D) → Fin A) (labelR : Fin (V*D) → Fin (A*A)) :
    (questionLaw (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA) hE).prob
      (fun z => RegularEndpointGame.questionProject g hA z.1 z.2 (labelR z.2)=labelL z.1)=
      ((satisfiedEdges (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA).left
        (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA).right
        (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA).project labelL labelR).card : ℝ)/
        (RegularConstraintGame.edgeCount V D : ℝ) :=
  question_acceptance_eq_count _ hE _ (RegularEndpointGame.questionProject_agrees g hA hloc) _ _

/-- Encoding a full independent table of edge samples produces the exact
uniform law on the finite repeated-edge index, including the t=0 case. -/
theorem encoded_edge_product (E : Nat) (hE : 0<E) (t : Nat) :
    ((edgeLaw E hE).iid t).map finFunctionFinEquiv=edgeLaw (E^t) (Nat.pow_pos hE) := by
  let : Nonempty (Fin E) := ⟨⟨0,hE⟩⟩
  let : Nonempty (Fin (E^t)) := ⟨⟨0,Nat.pow_pos hE⟩⟩
  change ((FiniteRealLaw.uniform (Fin E)).iid t).map finFunctionFinEquiv=
    FiniteRealLaw.uniform (Fin (E^t))
  rw [FiniteRealLaw.iid,←FiniteRealLaw.uniform_pi]
  exact FiniteRealLaw.uniform_map_equivalence finFunctionFinEquiv

theorem independent_questions {q m n E : Nat} (g : Game q q m n E) (hE : 0<E) (t : Nat) :
    ((edgeLaw E hE).iid t).map (fun edges i => (g.left (edges i),g.right (edges i)))=
      (questionLaw g hE).iid t := by
  exact FiniteRealLaw.independent_map (fun _ : Fin t => edgeLaw E hE)
    (fun _ e => (g.left e,g.right e))

def packQuestions {q t : Nat} (x : Fin t → Fin q × Fin q) : Fin (q^t) × Fin (q^t) :=
  (finFunctionFinEquiv (fun i => (x i).1),finFunctionFinEquiv (fun i => (x i).2))

/-- This is the full law needed to attach an ordinary two-prover repetition
theorem: every coordinate is independently sampled from the base question law.
No uniform-question simplification is used or needed for this identity. -/
theorem repeated_question_law {q m n E : Nat} (g : Game q q m n E) (hE : 0<E) (t : Nat) :
    questionLaw (repeated g t) (Nat.pow_pos hE)=
      ((questionLaw g hE).iid t).map packQuestions := by
  rw [questionLaw,←encoded_edge_product E hE t,FiniteRealLaw.map_map,
    ←independent_questions g hE t,FiniteRealLaw.map_map]
  congr 1
  funext edges
  simp only [Function.comp_def,repeated,Equiv.symm_apply_apply,packQuestions]

end NuSeal.Exploration.ProjectionGameProbability

#print axioms NuSeal.Exploration.ProjectionGameProbability.question_acceptance_eq_count
#print axioms NuSeal.Exploration.ProjectionGameProbability.regular_question_acceptance
#print axioms NuSeal.Exploration.ProjectionGameProbability.encoded_edge_product
#print axioms NuSeal.Exploration.ProjectionGameProbability.repeated_question_law
