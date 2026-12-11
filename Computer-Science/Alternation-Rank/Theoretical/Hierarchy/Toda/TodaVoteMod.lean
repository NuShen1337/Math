import Theoretical.Hierarchy.Toda.TodaVote
import Mathlib.Data.Nat.ModEq

namespace NPOracle.TodaVote

variable {A : Type} [Fintype A]

theorem all_count (ok : A → Prop) (n : Nat) :
    eventCount (Fin n → A) (fun x => ∀ i, ok (x i)) = (eventCount A ok)^n := by
  let e : {x : Fin n → A // ∀ i, ok (x i)} ≃ (Fin n → {a // ok a}) :=
    { toFun := fun x i => ⟨x.val i,x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card,eventCount_card,Nat.card_congr e,Nat.card_fun,Nat.card_fin]

omit [Fintype A] in
theorem complementary {n : Nat} (v : A → Bool) (x : Fin n → A) :
    score v x + score (fun a => !v a) x = n := by
  unfold score
  rw [← Finset.sum_add_distrib]
  have one (i : Fin n) : (v (x i)).toNat + (!v (x i)).toNat = 1 := by
    cases v (x i) <;> rfl
  simp [one]

theorem split_vote (ok : A → Prop) (v : A → Bool) (b : Nat) :
    (eventCount A ok)^(2*b+1) = ways ok v (2*b+1) (b+1) +
      ways ok (fun a => !v a) (2*b+1) (b+1) := by
  rw [← all_count]
  unfold ways
  apply partition
  · intro x
    have h := complementary v x
    unfold reach
    exact ⟨fun all => by
      by_cases yes : b+1 ≤ score v x
      · exact .inl ⟨all,yes⟩
      · exact .inr ⟨all,by omega⟩,fun h => h.elim And.left And.left⟩
  · intro x hx hy
    have e := complementary v x
    have a := hx.2
    have c := hy.2
    omega

/-- When the total is one modulo the target power, one of the two
strict majority counts vanishes and the other is one modulo that power. -/
theorem majority_mod (ok : A → Prop) (v : A → Bool) (b : Nat)
    (unit : eventCount A ok ≡ 1 [MOD 2^(b+1)]) :
    ways ok v (2*b+1) (b+1) ≡ (eventCount A (fun a => ok a ∧ v a = true)) % 2
      [MOD 2^(b+1)] := by
  let yes := eventCount A (fun a => ok a ∧ v a = true)
  let no := eventCount A (fun a => ok a ∧ (!v a) = true)
  have split : eventCount A ok = yes + no := by
    apply partition
    · intro a; cases v a <;> simp
    · intro a; cases v a <;> simp
  rcases Nat.mod_two_eq_zero_or_one yes with h | h
  · rw [show eventCount A (fun a => ok a ∧ v a = true) % 2 = 0 from h]
    exact Nat.modEq_zero_iff_dvd.mpr (divisible ok v (Nat.dvd_of_mod_eq_zero h) _ _)
  · rw [show eventCount A (fun a => ok a ∧ v a = true) % 2 = 1 from h]
    have unit2 := unit.of_dvd (show 2 ∣ 2^(b+1) from dvd_pow_self _ (by omega))
    change eventCount A ok % 2 = 1 % 2 at unit2
    rw [split] at unit2
    have ev : 2 ∣ no := by omega
    have right := Nat.modEq_zero_iff_dvd.mpr (divisible ok (fun a => !v a) ev (2*b+1) (b+1))
    have both := unit.pow (2*b+1)
    rw [split_vote ok v,one_pow] at both
    exact Nat.ModEq.add_right_cancel right (by simpa using both)

end NPOracle.TodaVote
