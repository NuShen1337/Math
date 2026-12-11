import Theoretical.Source.HolensteinBridgeLaw
import Theoretical.Transfer.RepeatedEndpointPresentation
import Theoretical.Source.RegularConstraintValue

/-! The actual ordinary question game and its actual OAI repetition.
All question collisions retain their occurrence multiplicity. The strategy
conversion encodes entire tuples, and does not impose coordinatewise play. -/
noncomputable section
namespace NuSeal.Exploration.HolensteinBridge
open OAI.UniqueGamesTheorem.Foundations.Games
open ProjectionListRounding ProjectionGameRepetition ProjectionGameProbability

/-- The predicate is the supplied endpoint projection; the distribution is
exactly the pushforward of the uniform law on edge occurrences. -/
def ordinaryGame {q m n E : Nat} (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m) : Game (Fin q) (Fin q) (Fin m) (Fin n) where
  questions := toDistribution (questionLaw g hE)
  accepts x y a b := decide (base x y b=a)

theorem ordinary_success_eq_probability {q m n E : Nat}
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (strategy : Strategy (Fin q) (Fin q) (Fin m) (Fin n)) :
    (ordinaryGame g hE base).success strategy =
      (questionLaw g hE).prob (fun z => base z.1 z.2 (strategy.2 z.2)=strategy.1 z.1) :=
  probability_toDistribution _ _

theorem ordinary_success_eq_count {q m n E : Nat}
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a)
    (strategy : Strategy (Fin q) (Fin q) (Fin m) (Fin n)) :
    (ordinaryGame g hE base).success strategy =
      ((satisfiedEdges g.left g.right g.project strategy.1 strategy.2).card : ℝ)/(E : ℝ) := by
  rw [ordinary_success_eq_probability]
  exact question_acceptance_eq_count g hE base hbase strategy.1 strategy.2

/-- Every encoded full-tuple labeling is an unrestricted legal OAI strategy. -/
def tupleStrategy {q m n : Nat} (t : Nat)
    (left : Fin (q^t) → Fin (m^t)) (right : Fin (q^t) → Fin (n^t)) :
    Strategy (Fin t → Fin q) (Fin t → Fin q) (Fin t → Fin m) (Fin t → Fin n) :=
  (fun x => finFunctionFinEquiv.symm (left (finFunctionFinEquiv x)),
   fun y => finFunctionFinEquiv.symm (right (finFunctionFinEquiv y)))

/-- Inverse encoding of every OAI full-tuple strategy. -/
def encodedStrategy {q m n : Nat} (t : Nat)
    (strategy : Strategy (Fin t → Fin q) (Fin t → Fin q)
      (Fin t → Fin m) (Fin t → Fin n)) :
    (Fin (q^t) → Fin (m^t)) × (Fin (q^t) → Fin (n^t)) :=
  (fun x => finFunctionFinEquiv (strategy.1 (finFunctionFinEquiv.symm x)),
   fun y => finFunctionFinEquiv (strategy.2 (finFunctionFinEquiv.symm y)))

/-- The correspondence is onto all OAI strategies, not merely product strategies. -/
theorem tupleStrategy_encodedStrategy {q m n : Nat} (t : Nat)
    (strategy : Strategy (Fin t → Fin q) (Fin t → Fin q)
      (Fin t → Fin m) (Fin t → Fin n)) :
    tupleStrategy t (encodedStrategy t strategy).1 (encodedStrategy t strategy).2=strategy := by
  apply Prod.ext <;> funext question <;>
    simp only [tupleStrategy,encodedStrategy,Equiv.symm_apply_apply]

/-- Exact repeated probability, including arbitrary dependence on the entire
local question tuple and the zero-repetition case. -/
theorem repeated_success_eq_product {q m n E : Nat}
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m) (t : Nat)
    (left : Fin (q^t) → Fin (m^t)) (right : Fin (q^t) → Fin (n^t)) :
    ((ordinaryGame g hE base).repetition t).success (tupleStrategy t left right) =
      (((questionLaw g hE).iid t).map packQuestions).prob
        (fun z => RepeatedEndpointPresentation.project base t z.1 z.2 (right z.2)=left z.1) := by
  classical
  unfold Game.success
  change (((toDistribution (questionLaw g hE)).iid t).transport
    (Game.tupleQuestionEquiv t)).probability _ = _
  rw [FiniteDistribution.probability_transport, ←toDistribution_iid,
    FiniteRealLaw.prob_map, ←probability_toDistribution]
  congr 1
  funext questions
  simp only [Game.wins, Game.repetition, ordinaryGame, tupleStrategy,
    Game.tupleQuestionEquiv, decide_eq_true_eq, RepeatedEndpointPresentation.project_eq_iff,
    packQuestions, Equiv.symm_apply_apply]
  rfl

/-- Actual OAI repeated-game success equals the concrete satisfied-edge count. -/
theorem repeated_success_eq_count {q m n E : Nat}
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a) (t : Nat)
    (left : Fin (q^t) → Fin (m^t)) (right : Fin (q^t) → Fin (n^t)) :
    ((ordinaryGame g hE base).repetition t).success (tupleStrategy t left right) =
      ((satisfiedEdges (repeated g t).left (repeated g t).right
        (repeated g t).project left right).card : ℝ)/((E^t : Nat) : ℝ) := by
  rw [repeated_success_eq_product]
  exact RepeatedEndpointPresentation.product_experiment_eq_count g hE base hbase t left right

/-- The same exact count identity for an arbitrary OAI repeated strategy. -/
theorem arbitrary_repeated_success_eq_count {q m n E : Nat}
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a) (t : Nat)
    (strategy : Strategy (Fin t → Fin q) (Fin t → Fin q)
      (Fin t → Fin m) (Fin t → Fin n)) :
    ((ordinaryGame g hE base).repetition t).success strategy =
      ((satisfiedEdges (repeated g t).left (repeated g t).right
        (repeated g t).project (encodedStrategy t strategy).1
          (encodedStrategy t strategy).2).card : ℝ)/((E^t : Nat) : ℝ) := by
  rw [←repeated_success_eq_count g hE base hbase t,
    tupleStrategy_encodedStrategy]

/-- The repaired regular constraint game is an actual OAI game. -/
def regularGame {V D A : Nat} (g : RegularConstraintGame.Data V D A)
    (hA : 0<A) (hE : 0<RegularConstraintGame.edgeCount V D) :
    Game (Fin (V*D)) (Fin (V*D)) (Fin A) (Fin (A*A)) :=
  ordinaryGame (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA)
    hE (RegularEndpointGame.questionProject g hA)

/-- All ordinary strategies are quantified before taking the true finite maximum. -/
theorem regular_value_le {V D A : Nat} (g : RegularConstraintGame.Data V D A)
    (hA : 0<A) (hE : 0<RegularConstraintGame.edgeCount V D)
    (hloc : RegularConstraintGame.LocallySatisfiable (RegularEndpointGame.diagonalized g))
    (gap : ℝ)
    (hconstraint : ∀ label : Fin V → Fin A,
      ((RegularConstraintGame.constraintSatisfied g label).card : ℝ)≤(1-gap)*(V*D : Nat)) :
    letI : Nonempty (Fin A) := ⟨⟨0,hA⟩⟩
    letI : Nonempty (Fin (A*A)) := ⟨⟨0,Nat.mul_pos hA hA⟩⟩
    (regularGame g hA hE).value ≤ 1-gap/2 := by
  let : Nonempty (Fin A) := ⟨⟨0,hA⟩⟩
  let : Nonempty (Fin (A*A)) := ⟨⟨0,Nat.mul_pos hA hA⟩⟩
  apply (Game.value_le_iff _ _).mpr
  intro strategy
  rw [regularGame, ordinary_success_eq_probability]
  exact RegularConstraintValue.question_probability_le g hA hE hloc gap hconstraint
    strategy.1 strategy.2

end NuSeal.Exploration.HolensteinBridge

#print axioms NuSeal.Exploration.HolensteinBridge.repeated_success_eq_count
#print axioms NuSeal.Exploration.HolensteinBridge.regular_value_le
