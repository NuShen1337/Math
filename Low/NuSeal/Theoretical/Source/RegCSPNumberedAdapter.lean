import Theoretical.Transfer.RegularEndpointGame
import Complexitylib.Classes.PCP.Internal.NumEnc
import Complexitylib.Classes.PCP.Internal.RegCSP

/-! Exact finite transport of the checked complexitylib RegCSP datatype.
No correspondence, probability law, or hardness assertion is postulated.
Every dart occurrence is retained, including loops and parallel darts.
This version uses explicit structured NumEnc indices, never arbitrary equivFin.
-/
noncomputable section
namespace NuSeal.Exploration.RegCSPNumberedAdapter
open RegularConstraintGame
open scoped BigOperators

variable {α : Type} [Fintype α] (R : Complexity.RegCSP α)
  [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D] [Complexity.NumEnc α]

/-- Structured numerical enumerations supplied by the checked NumEnc instances. -/
def vertexEquiv : R.graph.V ≃ Fin R.graph.order := Complexity.NumEnc.equivFinCard _
def degreeEquiv : R.graph.D ≃ Fin R.graph.deg := Complexity.NumEnc.equivFinCard _
def alphabetEquiv (_R : Complexity.RegCSP α) : α ≃ Fin (Fintype.card α) := Complexity.NumEnc.equivFinCard _
def dartEquiv : R.Dart ≃ Fin (R.graph.order * R.graph.deg) :=
  (Equiv.prodCongr (vertexEquiv R) (degreeEquiv R)).trans finProdFinEquiv

/-- The given upstream involution supplies both inverse laws. -/
def rotationEquiv : R.Dart ≃ R.Dart where
  toFun := R.graph.rot
  invFun := R.graph.rot
  left_inv := R.graph.rot_involutive
  right_inv := R.graph.rot_involutive

def data : Data R.graph.order R.graph.deg (Fintype.card α) where
  rotate := (dartEquiv R).symm.trans ((rotationEquiv R).trans (dartEquiv R))
  constraint p x y :=
    let q := (dartEquiv R).symm p
    R.rel q.1 q.2 ((alphabetEquiv R).symm x) ((alphabetEquiv R).symm y)

omit [Fintype α] [Complexity.NumEnc α] in
@[simp] theorem vertex_encode (p : R.Dart) :
    vertex (dartEquiv R p) = vertexEquiv R p.1 := by
  simp [vertex, dartEquiv]

@[simp] theorem rotate_encode (p : R.Dart) :
    (data R).rotate (dartEquiv R p) = dartEquiv R (R.graph.rot p) := by
  simp [data, rotationEquiv]
  rfl

@[simp] theorem neighbor_encode (p : R.Dart) :
    neighbor (data R) (dartEquiv R p) = vertexEquiv R (R.graph.nbr p.1 p.2) := by
  rw [neighbor, rotate_encode, vertex_encode]
  rfl

theorem data_rotation_involutive : Function.Involutive (data R).rotate := by
  intro p
  obtain ⟨q, rfl⟩ := (dartEquiv R).surjective p
  rw [rotate_encode, rotate_encode, R.graph.rot_involutive]

@[simp] theorem constraint_encode (p : R.Dart) (x y : α) :
    (data R).constraint (dartEquiv R p) (alphabetEquiv R x) (alphabetEquiv R y) =
      R.rel p.1 p.2 x y := by
  simp [data]

/-- Both directions of the assignment transport are constructed explicitly. -/
def assignmentEquiv : R.Assignment ≃ (Fin R.graph.order → Fin (Fintype.card α)) where
  toFun a v := alphabetEquiv R (a ((vertexEquiv R).symm v))
  invFun a v := (alphabetEquiv R).symm (a (vertexEquiv R v))
  left_inv a := by funext v; simp
  right_inv a := by funext v; simp

omit [Complexity.NumEnc R.graph.D] in
@[simp] theorem assignment_encode (a : R.Assignment) (v : R.graph.V) :
    assignmentEquiv R a (vertexEquiv R v) = alphabetEquiv R (a v) := by
  simp [assignmentEquiv]

/-- Every single global constraint result agrees as a Bool. -/
@[simp] theorem global_constraint (a : R.Assignment) (p : R.Dart) :
    (data R).constraint (dartEquiv R p)
      (assignmentEquiv R a (vertex (dartEquiv R p)))
      (assignmentEquiv R a (neighbor (data R) (dartEquiv R p))) = R.satisfies a p := by
  simp [Complexity.RegCSP.satisfies]

theorem satisfiable_iff : R.Satisfiable ↔
    ∃ a : Fin R.graph.order → Fin (Fintype.card α), ∀ p,
      (data R).constraint p (a (vertex p)) (a (neighbor (data R) p)) = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨assignmentEquiv R a, ?_⟩
    intro p
    obtain ⟨q, rfl⟩ := (dartEquiv R).surjective p
    exact (global_constraint R a q).trans (ha q)
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (assignmentEquiv R).surjective a
    refine ⟨b, ?_⟩
    intro p
    exact (global_constraint R b p).symm.trans (ha (dartEquiv R p))

def unsatisfied (a : Fin R.graph.order → Fin (Fintype.card α)) :
    Finset (Fin (R.graph.order * R.graph.deg)) :=
  Finset.univ.filter (fun p => ¬ (data R).constraint p (a (vertex p))
    (a (neighbor (data R) p)) = true)

/-- Uniform dart mass is preserved exactly at the level of rejected counts. -/
theorem unsatisfied_card (a : R.Assignment) :
    (unsatisfied R (assignmentEquiv R a)).card = (R.unsatDarts a).card := by
  rw [unsatisfied, Complexity.RegCSP.unsatDarts, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (dartEquiv R)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [global_constraint, Complexity.RegCSP.Satisfies]
  rfl

/-- The corresponding accepted count is preserved without collapsing darts. -/
theorem satisfied_card (a : R.Assignment) :
    (constraintSatisfied (data R) (assignmentEquiv R a)).card =
      (Finset.univ.filter (fun p : R.Dart => R.Satisfies a p)).card := by
  rw [constraintSatisfied, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (dartEquiv R)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [global_constraint, Complexity.RegCSP.Satisfies]
  rfl

theorem satisfied_add_unsatisfied (a : Fin R.graph.order → Fin (Fintype.card α)) :
    (constraintSatisfied (data R) a).card + (unsatisfied R a).card =
      R.graph.order * R.graph.deg := by
  simpa only [constraintSatisfied, unsatisfied, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p =>
      (data R).constraint p (a (vertex p)) (a (neighbor (data R) p)) = true)

theorem unsatFrac_eq (a : R.Assignment) :
    R.unsatFrac a = ((unsatisfied R (assignmentEquiv R a)).card : ℚ) /
      (R.graph.order * R.graph.deg : ℕ) := by
  rw [unsatisfied_card]
  rfl

/-- Loop diagonalization does not change any transported global result. -/
theorem diagonalized_global_constraint (a : R.Assignment) (p : R.Dart) :
    (RegularEndpointGame.diagonalized (data R)).constraint (dartEquiv R p)
      (assignmentEquiv R a (vertex (dartEquiv R p)))
      (assignmentEquiv R a (neighbor
        (RegularEndpointGame.diagonalized (data R)) (dartEquiv R p))) = R.satisfies a p := by
  rw [RegularEndpointGame.diagonalized_global_constraint, global_constraint]

theorem diagonalized_satisfied_card (a : R.Assignment) :
    (constraintSatisfied (RegularEndpointGame.diagonalized (data R))
      (assignmentEquiv R a)).card =
      (Finset.univ.filter (fun p : R.Dart => R.Satisfies a p)).card := by
  rw [RegularEndpointGame.diagonalized_satisfied, satisfied_card]

/-- The dimensions retain the original vertex/degree/alphabet cardinalities. -/
theorem game_balanced (hA : 0 < Fintype.card α) :
    ProjectionCover.Balanced
      (game (RegularEndpointGame.diagonalized (data R)) hA) (2 * R.graph.deg) :=
  RegularConstraintGame.game_balanced _ hA

theorem question_presentation (hA : 0 < Fintype.card α)
    (hloc : LocallySatisfiable (RegularEndpointGame.diagonalized (data R))) :
    RegularEndpointGame.EndpointDetermined
      (game (RegularEndpointGame.diagonalized (data R)) hA) :=
  RegularEndpointGame.game_endpointDetermined _ hA hloc

/-- If diagonal local repair exposes an empty constraint, the original CSP
has no global satisfying assignment. This is a sound finite NO branch. -/
theorem locally_satisfiable_of_satisfiable (hsat : R.Satisfiable) :
    LocallySatisfiable (RegularEndpointGame.diagonalized (data R)) := by
  obtain ⟨a, ha⟩ := hsat
  intro p
  obtain ⟨q, rfl⟩ := (dartEquiv R).surjective p
  refine ⟨assignmentEquiv R a (vertex (dartEquiv R q)),
    assignmentEquiv R a (neighbor
      (RegularEndpointGame.diagonalized (data R)) (dartEquiv R q)), ?_⟩
  exact (diagonalized_global_constraint R a q).trans (ha q)

theorem not_satisfiable_of_empty_diagonal_constraint
    (h : ¬ LocallySatisfiable (RegularEndpointGame.diagonalized (data R))) :
    ¬ R.Satisfiable := fun hs => h (locally_satisfiable_of_satisfiable R hs)

/-- Exact completeness reaches the diagonalized, balanced finite game. -/
theorem game_complete_of_satisfiable (hA : 0 < Fintype.card α) (hsat : R.Satisfiable) :
    ∃ left : Fin (R.graph.order * R.graph.deg) → Fin (Fintype.card α),
    ∃ right : Fin (R.graph.order * R.graph.deg) → Fin (Fintype.card α * Fintype.card α), ∀ e,
      (game (RegularEndpointGame.diagonalized (data R)) hA).project e
        (right ((game (RegularEndpointGame.diagonalized (data R)) hA).right e)) =
      left ((game (RegularEndpointGame.diagonalized (data R)) hA).left e) := by
  obtain ⟨a, ha⟩ := hsat
  let b := assignmentEquiv R a
  refine ⟨liftedLeft b, liftedRight (RegularEndpointGame.diagonalized (data R)) b,
    RegularConstraintGame.game_complete _ hA b ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := (dartEquiv R).surjective p
  exact (diagonalized_global_constraint R a q).trans (ha q)

/-- Source dart soundness transfers to the actual game edge count with the
already proved factor-two loss. There is no change of input dimensions. -/
theorem game_sound_count_from_source (hA : 0 < Fintype.card α)
    (hloc : LocallySatisfiable (RegularEndpointGame.diagonalized (data R)))
    (B : Nat)
    (hsound : ∀ a : R.Assignment,
      (Finset.univ.filter (fun p : R.Dart => R.Satisfies a p)).card ≤ B)
    (left : Fin (R.graph.order * R.graph.deg) → Fin (Fintype.card α))
    (right : Fin (R.graph.order * R.graph.deg) →
      Fin (Fintype.card α * Fintype.card α)) :
    (ProjectionListRounding.satisfiedEdges
      (game (RegularEndpointGame.diagonalized (data R)) hA).left
      (game (RegularEndpointGame.diagonalized (data R)) hA).right
      (game (RegularEndpointGame.diagonalized (data R)) hA).project left right).card ≤
      R.graph.deg * (R.graph.order * R.graph.deg + B) := by
  apply RegularConstraintGame.game_sound_count _ hA hloc
  intro a
  obtain ⟨b, rfl⟩ := (assignmentEquiv R).surjective a
  rw [diagonalized_satisfied_card]
  exact hsound b

omit [Fintype α] [Complexity.NumEnc R.graph.D] [Complexity.NumEnc α] in
@[simp] theorem vertexEquiv_val (v : R.graph.V) :
    (vertexEquiv R v).val=Complexity.NumEnc.enc v := rfl

omit [Fintype α] [Complexity.NumEnc R.graph.V] [Complexity.NumEnc α] in
@[simp] theorem degreeEquiv_val (d : R.graph.D) :
    (degreeEquiv R d).val=Complexity.NumEnc.enc d := rfl

omit [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D] in
@[simp] theorem alphabetEquiv_val (a : α) :
    (alphabetEquiv R a).val=Complexity.NumEnc.enc a := rfl

end NuSeal.Exploration.RegCSPNumberedAdapter

#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.satisfiable_iff
#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.unsatisfied_card
#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.satisfied_card
#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.question_presentation

#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.game_complete_of_satisfiable
#print axioms NuSeal.Exploration.RegCSPNumberedAdapter.game_sound_count_from_source
