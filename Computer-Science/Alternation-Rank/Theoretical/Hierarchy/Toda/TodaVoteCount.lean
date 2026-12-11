import Theoretical.Hierarchy.Toda.TodaVoteModel
import Theoretical.Hierarchy.Toda.TodaVoteMod

namespace NPOracle.TodaVote

variable {m b : Nat}

theorem single {A : Type} [Fintype A] (a : A) :
    eventCount A (fun y => y = a) = 1 := by
  classical
  apply Finset.card_eq_one.mpr
  exact ⟨a,by ext; simp⟩

theorem bounded {A : Type} [Fintype A] (P : A → Prop) :
    eventCount A P ≤ Fintype.card A := by
  classical
  exact Finset.card_filter_le _ _

theorem valid_count (m b : Nat) :
    eventCount (Trial m b) valid = 1 + 2^m * 2^(b+1) := by
  rw [fiber,Fintype.sum_bool]
  have first : (fun a : Transcript m × Transcript (b+1) => valid (true,a)) =
      (fun a => a = ((fun _ => false),(fun _ => false))) := by
    funext a
    simp [valid,Prod.ext_iff]
  have second : (fun a : Transcript m × Transcript (b+1) => valid (false,a)) =
      (fun _ => True) := by funext a; simp [valid]
  rw [first,second]
  rw [single]
  simp [eventCount]

theorem hit_count (V : Transcript m → Bool) (b : Nat) :
    eventCount (Trial m b) (fun a => valid a ∧ hit V a = true) =
      eventCount (Transcript m) (fun x => V x = true) := by
  rw [fiber,Fintype.sum_bool]
  have first : (fun a : Transcript m × Transcript (b+1) =>
      valid (true,a) ∧ hit V (true,a) = true) = (fun _ => False) := by
    funext a
    simp [hit]
  have second : (fun a : Transcript m × Transcript (b+1) =>
      valid (false,a) ∧ hit V (false,a) = true) =
      (fun a => V a.1 = true ∧ a.2 = (fun _ => false)) := by
    funext a
    simp [valid,hit]
  rw [first,second,pair (fun x => V x = true) (fun y => y = fun _ => false)]
  rw [single]
  simp [eventCount]

theorem local_count (V : Transcript m → Bool) (b : Nat) :
    eventCount (Samples m b) (accept V) ≡
      eventCount (Transcript m) (fun x => V x = true) % 2 [MOD 2^(b+1)] := by
  rw [← hit_count V b]
  apply majority_mod valid (hit V) b
  rw [valid_count]
  have h : 2^m * 2^(b+1) ≡ 0 [MOD 2^(b+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  exact (h.add_left 1).trans (by rw [Nat.add_zero])

theorem sum_mod {A : Type} {d : Nat} (s : Finset A) (f g : A → Nat)
    (h : ∀ i, f i ≡ g i [MOD d]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD d] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

/-- The low b+1 digits of one positive count give the exact number of
odd fibers, including the endpoint where all 2^b fibers are odd. -/
theorem recover (V : Transcript b → Transcript m → Bool) :
    votes V % 2^(b+1) = eventCount (Transcript b) (fun r =>
      eventCount (Transcript m) (fun x => V r x = true) % 2 = 1) := by
  let P := fun r => eventCount (Transcript m) (fun x => V r x = true) % 2 = 1
  have e : votes V ≡ eventCount _ P [MOD 2^(b+1)] := by
    unfold votes
    rw [fiber,total P]
    apply sum_mod
    intro r
    have h := local_count (V r) b
    have eq : indicator (P r) 1 = eventCount _ (fun x => V r x = true) % 2 := by
      unfold P
      rcases Nat.mod_two_eq_zero_or_one (eventCount _ (fun x => V r x = true)) with l | l <;>
        simp [l,indicator]
    rw [eq]
    exact h
  have lt : eventCount _ P < 2^(b+1) := by
    have card : eventCount _ P ≤ Fintype.card (Transcript b) := bounded P
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at card
    exact card.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact Eq.trans e (Nat.mod_eq_of_lt lt)

end NPOracle.TodaVote
