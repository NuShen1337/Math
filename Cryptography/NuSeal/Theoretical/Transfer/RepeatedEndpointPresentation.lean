import Theoretical.Transfer.ProjectionGameProbability

/-! # Encoded repeated endpoint predicate and its exact product experiment

Arbitrary joint repeated strategies remain unrestricted. Both the distribution
and the all-coordinate acceptance predicate are tied to the concrete encoded
product game, providing the precise finite interface for parallel repetition.
-/
noncomputable section
namespace NuSeal.Exploration.RepeatedEndpointPresentation
open ProjectionCover ProjectionListRounding ProjectionGameRepetition ProjectionGameProbability

/-- Apply the base question-based projection coordinatewise. -/
def project {q m n : Nat} (base : Fin q → Fin q → Fin n → Fin m) (t : Nat)
    (left right : Fin (q^t)) (answer : Fin (n^t)) : Fin (m^t) :=
  finFunctionFinEquiv (fun i : Fin t => base (finFunctionFinEquiv.symm left i)
    (finFunctionFinEquiv.symm right i) (finFunctionFinEquiv.symm answer i))

theorem project_agrees {q m n E : Nat} (g : Game q q m n E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a) (t : Nat)
    (e : Fin (E^t)) (a : Fin (n^t)) :
    project base t ((repeated g t).left e) ((repeated g t).right e) a=(repeated g t).project e a := by
  simp only [project,repeated,Equiv.symm_apply_apply]
  congr 1
  funext i
  exact hbase _ _

theorem project_eq_iff {q m n : Nat} (base : Fin q → Fin q → Fin n → Fin m) (t : Nat)
    (left right : Fin (q^t)) (answer : Fin (n^t)) (label : Fin (m^t)) :
    project base t left right answer=label ↔ ∀ i : Fin t,
      base (finFunctionFinEquiv.symm left i) (finFunctionFinEquiv.symm right i)
        (finFunctionFinEquiv.symm answer i)=finFunctionFinEquiv.symm label i := by
  rw [project, ← Equiv.eq_symm_apply, funext_iff]

/-- This is the literal independent-question product law and the literal
all-coordinate verifier. The labeling functions may correlate all coordinates. -/
theorem product_experiment_eq_count {q m n E : Nat} (g : Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a) (t : Nat)
    (labelL : Fin (q^t) → Fin (m^t)) (labelR : Fin (q^t) → Fin (n^t)) :
    (((questionLaw g hE).iid t).map packQuestions).prob
      (fun questions => project base t questions.1 questions.2 (labelR questions.2)=labelL questions.1)=
      ((satisfiedEdges (repeated g t).left (repeated g t).right (repeated g t).project labelL labelR).card : ℝ)/
        ((E^t : Nat) : ℝ) := by
  rw [←repeated_question_law g hE t]
  exact question_acceptance_eq_count (repeated g t) (Nat.pow_pos hE)
    (project base t) (project_agrees g base hbase t) labelL labelR

end NuSeal.Exploration.RepeatedEndpointPresentation

#print axioms NuSeal.Exploration.RepeatedEndpointPresentation.project_agrees
#print axioms NuSeal.Exploration.RepeatedEndpointPresentation.product_experiment_eq_count
