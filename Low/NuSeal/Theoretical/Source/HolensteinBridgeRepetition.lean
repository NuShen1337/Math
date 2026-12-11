import Theoretical.Source.HolensteinBridgeGame
import Theoretical.Transfer.RepetitionBudget
import Theoretical.Source.ProjectionCoverGap32

/-! Actual application of the checked official Holenstein theorem. The
repetition budget is fixed from alphabet size and base gap before any graph,
and the conclusion is about every actual encoded repeated strategy. -/
noncomputable section
namespace NuSeal.Exploration.HolensteinBridge
open OAI.UniqueGamesTheorem.Foundations.Games
open OAI.UniqueGamesTheorem.Foundations.Repetition
open ProjectionListRounding ProjectionGameRepetition ProjectionGameProbability

/-- The official value theorem, applied to our concrete distribution and verifier. -/
theorem repeated_count_bound {q m n E : Nat} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (g : ProjectionCover.Game q q m n E) (hE : 0<E)
    (base : Fin q → Fin q → Fin n → Fin m)
    (hbase : ∀ e a, base (g.left e) (g.right e) a=g.project e a)
    (t : Nat) (v ell : ℝ) (hvalue : (ordinaryGame g hE base).value≤v)
    (hv : v<1) (hell : 1≤ell) (hlog : logTwo ((m : ℝ)*n)≤ell)
    (left : Fin (q^t) → Fin (m^t)) (right : Fin (q^t) → Fin (n^t)) :
    ((satisfiedEdges (repeated g t).left (repeated g t).right
      (repeated g t).project left right).card : ℝ)/((E^t : Nat) : ℝ) ≤
      (1-(1-v)^3/6000)^((t : ℝ)/ell) := by
  rw [←repeated_success_eq_count g hE base hbase t left right]
  apply (Game.success_le_value _ _).trans
  exact OAI.UniqueGamesTheorem.Foundations.Repetition.holenstein_repetition_value
    (ordinaryGame g hE base) t hvalue hv hell (by simpa only [Fintype.card_fin] using hlog)

/-- A natural multiple of the alphabet budget eliminates the real-exponent
rounding boundary exactly, rather than replacing OAI's real division by Nat division. -/
theorem fixed_real_exponent_budget (gap : ℝ) (hgap : 0<gap)
    (ell : Nat) (hell : 0<ell) :
    ∃ t : Nat, 0<t ∧ (RepetitionBudget.decay gap)^((t : ℝ)/(ell : ℝ))<(1/32768 : ℝ) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ)<1/32768)
    (RepetitionBudget.decay_lt_one gap hgap)
  have hkpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    simp [hz] at hk
    linarith
  refine ⟨ell*k,Nat.mul_pos hell hkpos,?_⟩
  have he : (ell : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hell
  have hquot : ((ell*k : Nat) : ℝ)/(ell : ℝ)=(k : ℝ) := by
    push_cast
    field_simp
  rw [hquot, Real.rpow_natCast]
  exact hk

/-- Fixed alphabet and gap choose one repetition count, before V, D and g.
The only source premise is the base CSP count gap; repeated soundness is proved
by the actual audited Holenstein root, not supplied as an assumption. -/
theorem fixed_regular_repeated_soundness (A : Nat) (hA : 0<A) (gap : ℝ) (hgap : 0<gap) :
    ∃ t : Nat, 0<t ∧ ∀ (V D : Nat) (g : RegularConstraintGame.Data V D A)
      (_hE : 0<RegularConstraintGame.edgeCount V D),
      RegularConstraintGame.LocallySatisfiable (RegularEndpointGame.diagonalized g) →
      (∀ label : Fin V → Fin A,
        ((RegularConstraintGame.constraintSatisfied g label).card : ℝ)≤(1-gap)*(V*D : Nat)) →
      ∀ (left : Fin ((V*D)^t) → Fin (A^t))
        (right : Fin ((V*D)^t) → Fin ((A*A)^t)),
      32768*(satisfiedEdges
        (repeated (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA) t).left
        (repeated (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA) t).right
        (repeated (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA) t).project
        left right).card < (RegularConstraintGame.edgeCount V D)^t := by
  let : Nonempty (Fin A) := ⟨⟨0,hA⟩⟩
  let : Nonempty (Fin (A*A)) := ⟨⟨0,Nat.mul_pos hA hA⟩⟩
  obtain ⟨ell,hell⟩ := exists_nat_ge (max 1 (logTwo ((A : ℝ)*(A*A : Nat))))
  have hellOne : (1 : ℝ)≤ell := (le_max_left _ _).trans hell
  have hellPos : 0<ell := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) hellOne)
  have hlog : logTwo ((A : ℝ)*(A*A : Nat))≤ell := (le_max_right _ _).trans hell
  obtain ⟨t,ht,hdecay⟩ := fixed_real_exponent_budget (gap/2) (half_pos hgap) ell hellPos
  refine ⟨t,ht,?_⟩
  intro V D g hE hloc hconstraint left right
  have hv := regular_value_le g hA hE hloc gap hconstraint
  have hbound := repeated_count_bound
    (RegularConstraintGame.game (RegularEndpointGame.diagonalized g) hA) hE
    (RegularEndpointGame.questionProject g hA)
    (RegularEndpointGame.questionProject_agrees g hA hloc) t (1-gap/2) ell hv
    (by linarith) hellOne hlog left right
  have hdecay' : (1-(1-(1-gap/2))^3/6000)^((t : ℝ)/(ell : ℝ))<(1/32768 : ℝ) := by
    simpa only [RepetitionBudget.decay, sub_sub_cancel] using hdecay
  exact RepetitionBudget.strict_count_of_probability_bound _ _ (Nat.pow_pos hE)
    _ hdecay' hbound

end NuSeal.Exploration.HolensteinBridge

#print axioms NuSeal.Exploration.HolensteinBridge.repeated_count_bound
#print axioms NuSeal.Exploration.HolensteinBridge.fixed_real_exponent_budget
#print axioms NuSeal.Exploration.HolensteinBridge.fixed_regular_repeated_soundness
