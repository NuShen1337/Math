import Theoretical.Source.RegularConstraintGame

/-! # Endpoint-determined presentation, including self-loop constraints

The repeated-game theorem for ordinary two-prover games must see a predicate
of the two questions and answers. A private choice between the endpoints of a
self-loop cannot secretly change this predicate. Restricting local self-loop
answers to the diagonal preserves every global CSP assignment and fixes this
representation issue before constructing the game.
-/
namespace NuSeal.Exploration.RegularEndpointGame
open RegularConstraintGame ProjectionCover ProjectionListRounding

/-- Self-loop constraints are checked only on diagonal pairs. No global
satisfiability test occurs; the transformation is local to the input table. -/
def diagonalized {V D A : Nat} (g : Data V D A) : Data V D A where
  rotate := g.rotate
  constraint dart x y :=
    if vertex dart=neighbor g dart then decide (x=y) && g.constraint dart x y
    else g.constraint dart x y

@[simp] theorem diagonalized_neighbor {V D A : Nat} (g : Data V D A) (dart : Fin (V*D)) :
    neighbor (diagonalized g) dart=neighbor g dart := rfl

@[simp] theorem diagonalized_global_constraint {V D A : Nat} (g : Data V D A)
    (label : Fin V → Fin A) (dart : Fin (V*D)) :
    (diagonalized g).constraint dart (label (vertex dart)) (label (neighbor (diagonalized g) dart))=
      g.constraint dart (label (vertex dart)) (label (neighbor g dart)) := by
  rw [diagonalized_neighbor]
  by_cases h : vertex dart=neighbor g dart <;> simp [diagonalized,h]

theorem diagonalized_satisfied {V D A : Nat} (g : Data V D A) (label : Fin V → Fin A) :
    constraintSatisfied (diagonalized g) label=constraintSatisfied g label := by
  ext dart
  simp only [constraintSatisfied,Finset.mem_filter,Finset.mem_univ,true_and,diagonalized_global_constraint]

/-- Every repaired answer on a self-loop is diagonal, even on malformed raw
answer labels that were replaced by the explicit finite-search default. -/
theorem validPair_self_loop {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable (diagonalized g)) (dart : Fin (V*D))
    (hloop : vertex dart=neighbor g dart) (answer : Fin (A*A)) :
    (validPair (diagonalized g) hA dart answer).1=(validPair (diagonalized g) hA dart answer).2 := by
  have h := validPair_valid (diagonalized g) hA hloc dart answer
  simp only [diagonalized,hloop,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

/-- A total question-based projection. Question pairs outside the actual edge
support may receive arbitrary values; they have zero probability. -/
def questionProject {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (leftQuestion rightQuestion : Fin (V*D)) (answer : Fin (A*A)) : Fin A :=
  let p := validPair (diagonalized g) hA rightQuestion answer
  if vertex leftQuestion=vertex rightQuestion then p.1 else p.2

/-- The question predicate agrees with the actual edge experiment, including
parallel darts and all self-loops. -/
theorem questionProject_agrees {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable (diagonalized g)) (e : Fin (edgeCount V D)) (answer : Fin (A*A)) :
    questionProject g hA ((game (diagonalized g) hA).left e)
      ((game (diagonalized g) hA).right e) answer = (game (diagonalized g) hA).project e answer := by
  obtain ⟨⟨dart,side,copy⟩,rfl⟩ := (edgeIndex V D).surjective e
  rw [game_left_edge,game_right_edge,game_project_edge]
  simp only [questionProject,vertex,Equiv.symm_apply_apply]
  by_cases hs : side=0
  · simp [endpoint,hs,vertex]
  · simp only [hs,ite_false,endpoint,diagonalized_neighbor]
    change (if neighbor g dart=vertex dart then (validPair (diagonalized g) hA dart answer).1
      else (validPair (diagonalized g) hA dart answer).2)=(validPair (diagonalized g) hA dart answer).2
    by_cases hloop : vertex dart=neighbor g dart
    · rw [ite_eq_left hloop.symm]
      exact validPair_self_loop g hA hloc dart hloop answer
    · rw [ite_eq_right (Ne.symm hloop)]

def EndpointDetermined {q m n E : Nat} (g : Game q q m n E) : Prop :=
  ∀ e e', g.left e=g.left e' → g.right e=g.right e' → ∀ answer, g.project e answer=g.project e' answer

theorem game_endpointDetermined {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable (diagonalized g)) : EndpointDetermined (game (diagonalized g) hA) := by
  intro e e' hl hr answer
  rw [←questionProject_agrees g hA hloc e answer,←questionProject_agrees g hA hloc e' answer,hl,hr]

def questionPredicate {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (leftQuestion rightQuestion : Fin (V*D)) (leftAnswer : Fin A) (rightAnswer : Fin (A*A)) : Bool :=
  questionProject g hA leftQuestion rightQuestion rightAnswer == leftAnswer

theorem questionPredicate_agrees {V D A : Nat} (g : Data V D A) (hA : 0<A)
    (hloc : LocallySatisfiable (diagonalized g)) (e : Fin (edgeCount V D))
    (leftAnswer : Fin A) (rightAnswer : Fin (A*A)) :
    questionPredicate g hA ((game (diagonalized g) hA).left e) ((game (diagonalized g) hA).right e)
      leftAnswer rightAnswer = true ↔
      (game (diagonalized g) hA).project e rightAnswer=leftAnswer := by
  simp only [questionPredicate,beq_iff_eq,questionProject_agrees g hA hloc]

end NuSeal.Exploration.RegularEndpointGame

#print axioms NuSeal.Exploration.RegularEndpointGame.diagonalized_satisfied
#print axioms NuSeal.Exploration.RegularEndpointGame.game_endpointDetermined
#print axioms NuSeal.Exploration.RegularEndpointGame.questionPredicate_agrees
