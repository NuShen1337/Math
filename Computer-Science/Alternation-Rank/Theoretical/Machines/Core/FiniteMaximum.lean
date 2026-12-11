import Std

namespace NPOracle

theorem largestBelow (P : Nat → Prop) (b a : Nat) (ha : a ≤ b) (hp : P a) :
    ∃ c, P c ∧ c ≤ b ∧ ∀ d, P d → d ≤ b → d ≤ c := by
  induction b with
  | zero =>
    exact ⟨a, hp, ha, fun d _ hd => by omega⟩
  | succ b ih =>
    by_cases h : P (b + 1)
    · exact ⟨b + 1, h, Nat.le_refl _, fun _ _ hd => hd⟩
    · have ha' : a ≤ b := by
        apply Classical.byContradiction
        intro hn
        have he : a = b + 1 := by omega
        exact h (he ▸ hp)
      obtain ⟨c, hc, hcb, hmax⟩ := ih ha'
      refine ⟨c, hc, by omega, fun d hd hdb => hmax d hd ?_⟩
      apply Classical.byContradiction
      intro hn
      have he : d = b + 1 := by omega
      exact h (he ▸ hd)

end NPOracle
