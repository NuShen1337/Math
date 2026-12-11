import Theoretical.Hierarchy.Advice.BatchAdviceModel
import Theoretical.Witness.WitnessProbability

namespace NPOracle

namespace BatchAdvice

variable {t q : Nat}

private theorem event_decompose {A : Type} [Fintype A] (P Q : A → Prop) (h : ∀ x, Q x → P x) :
    eventCount A P = eventCount A Q + eventCount A (fun x => P x ∧ ¬ Q x) := by
  classical
  let S (R : A → Prop) := @Finset.filter A R (fun _ => Classical.propDecidable _) Finset.univ
  change (S P).card = (S Q).card + (S (fun x => P x ∧ ¬ Q x)).card
  have he : S P = S Q ∪ S (fun x => P x ∧ ¬ Q x) := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      by_cases hx : Q x
      · exact Or.inl hx
      · exact Or.inr ⟨hp, hx⟩
    · rintro (hq | ⟨hp, _⟩)
      · exact h x hq
      · exact hp
  rw [he]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact hy.2 hx

/-- Every changed run spends at least one missing YES occurrence. Multiple
copies of one question are charged as separate occurrences. -/
theorem missing_yes_budget (actual claim : Fin t → Fin q → Bool) (h : truthful actual claim)
    (out : Fin t → (Fin q → Bool) → Bool) (label : Bool) :
    correctCount out actual label + yesCount claim ≤ correctCount out claim label + yesCount actual := by
  classical
  let changed (i : Fin t) := actual i ≠ claim i
  let miss (p : Fin t × Fin q) := actual p.1 p.2 = true ∧ claim p.1 p.2 ≠ true
  have hmiss : yesCount actual = yesCount claim + eventCount _ miss :=
    event_decompose _ _ (fun p hp => h p.1 p.2 hp)
  have hpick (i : Fin t) (hi : changed i) : ∃ j, miss (i, j) := by
    by_contra! hn
    apply hi
    funext j
    exact Bool.eq_iff_iff.mpr ⟨fun ha => Classical.byContradiction fun hc => hn j ⟨ha, hc⟩, h i j⟩
  let source := @Finset.filter (Fin t) changed (fun _ => Classical.propDecidable _) Finset.univ
  let target := @Finset.filter (Fin t × Fin q) miss (fun _ => Classical.propDecidable _) Finset.univ
  have hsource (i : Fin t) (hi : i ∈ source) : changed i := by
    simpa [source] using hi
  let send (i : Fin t) (hi : i ∈ source) : Fin t × Fin q :=
    (i, Classical.choose (hpick i (hsource i hi)))
  have hchanged : eventCount (Fin t) changed ≤ eventCount (Fin t × Fin q) miss := by
    change source.card ≤ target.card
    let f (i : source) : target :=
      ⟨send i.val i.property, by
        have hh := Classical.choose_spec (hpick i.val (hsource i.val i.property))
        simpa [send, target] using hh⟩
    apply Finset.card_le_card_of_injective (f := f)
    intro i j he
    exact Subtype.ext (congrArg (fun x : target => x.val.1) he)
  let common (i : Fin t) := out i (actual i) = label ∧ out i (claim i) = label
  have hdecomp := event_decompose (fun i => out i (actual i) = label) common (fun _ hi => hi.1)
  have hsub₁ : eventCount (Fin t) common ≤ correctCount out claim label := eventCount_mono (fun _ ha => ha.2)
  have hsub₂ : eventCount (Fin t) (fun i => out i (actual i) = label ∧ ¬common i) ≤
      eventCount (Fin t) changed := by
    apply eventCount_mono
    intro i hi he
    exact hi.2 ⟨hi.1, by rw [← he]; exact hi.1⟩
  change correctCount out actual label = _ at hdecomp
  omega

/-- The finite soundness of the YES-occurrence advice in H2. A truthful
certificate reaching the lower YES threshold forces the same majority. -/
theorem advice_preserves_majority (actual claim : Fin t → Fin q → Bool)
    (h : truthful actual claim) (out : Fin t → (Fin q → Bool) → Bool) (label : Bool)
    (threshold missing : Nat) (ht : 4 ≤ t)
    (hn : 9 * t ≤ 10 * correctCount out actual label)
    (hthreshold : threshold ≤ yesCount claim)
    (htrue : yesCount actual ≤ threshold + missing)
    (hmissing : 10 * missing ≤ t + 10) :
    t < 2 * correctCount out claim label := by
  have hbound := missing_yes_budget actual claim h out label
  omega

end BatchAdvice

end NPOracle
