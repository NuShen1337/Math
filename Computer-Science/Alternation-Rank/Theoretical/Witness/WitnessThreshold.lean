import Paper.DecisionModel
import Theoretical.Rank.RankQueries

namespace NPOracle

namespace OrderedWitness

variable {a marks : Nat}

/-- A branch either accepts immediately at cut zero or guesses the mark at
the preceding label and performs one positive member test. -/
def threshold (cut : Nat) : WitnessQuestion a marks :=
  .nondet
    (fun br => (cut = 0 ∧ br = []) ∨
      ∃ i : Fin a, i.val + 1 = cut ∧ ∃ j : Fin marks, br = [((i, j), true)])
    1 (by
      rintro br (⟨_, rfl⟩ | ⟨_, _, _, rfl⟩) <;> simp)

theorem threshold_truth (cut : Nat) (k : Fin (a + 1)) (z : Witnesses a marks) :
    (threshold cut).truth (active k) z ↔ cut ≤ k.val := by
  constructor
  · rintro ⟨br, (⟨hz, _⟩ | ⟨i, hi, j, rfl⟩), haccept⟩
    · exact hz.symm ▸ Nat.zero_le _
    · have hm : Marked (active k) z (i, j) := (haccept _ List.mem_cons_self).mpr rfl
      exact hi ▸ Nat.succ_le_of_lt hm.1
  · intro h
    by_cases hz : cut = 0
    · exact ⟨[], Or.inl ⟨hz, rfl⟩, fun _ ha => False.elim (List.not_mem_nil ha)⟩
    · let i : Fin a := ⟨cut - 1, by have := k.isLt; omega⟩
      have hk : active k i := by simp [active, i]; omega
      refine ⟨[((i, z i), true)], Or.inr ⟨i, by dsimp [i]; omega, z i, rfl⟩, ?_⟩
      intro addr haddr
      have he := List.mem_singleton.mp haddr
      subst addr
      exact ⟨fun _ => rfl, fun _ => ⟨hk, rfl⟩⟩

theorem threshold_answer (cut : Nat) (k : Fin (a + 1)) (z : Witnesses a marks) :
    (threshold cut).answer (active k) z = decide (cut ≤ k.val) :=
  decide_eq_decide.mpr (threshold_truth cut k z)

/-- Every ordered monotone query can be realized on the hidden-witness family
using the same Boolean answer and a one-test nondeterministic verifier. -/
theorem monotone_query_realization (q : MonotoneTest (Fin (a + 1)) (· ≤ ·)) :
    ∃ query : WitnessQuestion a marks, query.cost ≤ 1 ∧
      ∀ k (z : Witnesses a marks), query.answer (active k) z = q.answer k := by
  obtain ⟨cut, _, hcut⟩ := monotone_chain_cut q.answer q.preserves
  refine ⟨threshold cut, Nat.le_refl _, fun k z => ?_⟩
  exact (threshold_answer cut k z).trans (hcut k).symm

end OrderedWitness

end NPOracle
