import Theoretical.Hierarchy.Toda.TodaRandomExistentialModel
import Theoretical.Hierarchy.Toda.TodaExistential

namespace NPOracle.TodaExistential

open ParityIsolation

private theorem sum_indicator {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ x : Ω, indicator (P x) (1 : Nat)) = eventCount Ω P := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem event_slices {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) :
    eventCount (A × B) (fun ab => P ab.1 ab.2) = ∑ a, eventCount B (P a) := by
  rw [← sum_indicator, Fintype.sum_prod_type]
  simp only [sum_indicator]

private theorem event_product {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    eventCount (A × B) (fun ab => P ab.1 ∧ Q ab.2) = eventCount A P * eventCount B Q := by
  classical
  rw [event_slices (fun a b => P a ∧ Q b)]
  have each (a : A) : eventCount B (fun b => P a ∧ Q b) = (if P a then 1 else 0) * eventCount B Q := by
    by_cases ha : P a <;> simp [ha, eventCount]
  simp_rw [each]
  rw [← Finset.sum_mul]
  exact congrArg (fun n => n * eventCount B Q) (sum_indicator P)

private theorem event_bound {A : Type} [Fintype A] (P : A → Prop) : eventCount A P ≤ Fintype.card A := by
  have h := eventCount_mono (Q := fun _ : A => True) (P := P) (fun _ _ => trivial)
  simpa [eventCount] using h

/-- The same seed is used for every candidate. A union bound controls the
event that any candidate is evaluated incorrectly. -/
theorem simultaneous_parity_error {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (truth : Transcript outer → Bool) (budget : Nat)
    (h : ∀ x, eventCount Seed (fun seed => parityBit (verify seed) x ≠ truth x) ≤ budget) :
    eventCount Seed (wrongSomewhere verify truth) ≤ (2 ^ outer) * budget := by
  classical
  let bad (x : Transcript outer) := @Finset.filter Seed (fun seed => parityBit (verify seed) x ≠ truth x)
    (fun _ => Classical.propDecidable _) Finset.univ
  have eq : @Finset.filter Seed (wrongSomewhere verify truth) (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ : Finset (Transcript outer)).biUnion bad := by
    ext seed
    simp only [bad, wrongSomewhere, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  change (@Finset.filter Seed (wrongSomewhere verify truth) (fun _ => Classical.propDecidable _) Finset.univ).card ≤ _
  rw [eq]
  calc
    _ ≤ ∑ x : Transcript outer, (bad x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Transcript outer, budget := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by simp

private theorem two_trials_failure {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (hsat : ∃ candidate, parityBit verify candidate = true) :
    9 * eventCount (DoubleTape outer) (fun tape => repeatedExistential verify tape = false) ≤ Fintype.card (DoubleTape outer) := by
  have h := (existential_parity_lifting verify).1 hsat
  have hb : (fun tape : DoubleTape outer => repeatedExistential verify tape = false) =
      (fun tape => existentialParity verify tape.1 = false ∧ existentialParity verify tape.2 = false) := by
    funext tape
    exact propext (by simp only [repeatedExistential, Bool.or_eq_false_iff])
  rw [hb, event_product (fun tape : BatchTape outer => existentialParity verify tape = false)
    (fun tape : BatchTape outer => existentialParity verify tape = false), Fintype.card_prod]
  have hh := Nat.mul_le_mul h h
  rwa [show (3 * eventCount (BatchTape outer) (fun tape => existentialParity verify tape = false)) *
      (3 * eventCount (BatchTape outer) (fun tape => existentialParity verify tape = false)) =
      9 * (eventCount (BatchTape outer) (fun tape => existentialParity verify tape = false) *
        eventCount (BatchTape outer) (fun tape => existentialParity verify tape = false)) by ring] at hh

private theorem trials_all_false {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (no : ∀ candidate, parityBit verify candidate = false) (tape : DoubleTape outer) :
    repeatedExistential verify tape = false := by
  simp only [repeatedExistential, (existential_parity_lifting verify).2 no, Bool.false_or]

/-- If the shared inner seed fails anywhere on at most one ninth of the
seed space, two independent isolation passes still give a bounded-error
simulation of the existential quantifier. The inner seed remains shared. -/
theorem shared_seed_existential {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (truth : Transcript outer → Bool) (answer : Bool)
    (correct : answer = true ↔ ∃ x, truth x = true)
    (hbad : 9 * eventCount Seed (wrongSomewhere verify truth) ≤ Fintype.card Seed) :
    3 * eventCount (Seed × DoubleTape outer) (fun tape => sharedExistential verify tape ≠ answer) ≤
      Fintype.card (Seed × DoubleTape outer) := by
  classical
  let sizes := Fintype.card (DoubleTape outer)
  let wrong := wrongSomewhere verify truth
  let perSeed (s : Seed) := eventCount (DoubleTape outer) (fun tape => repeatedExistential (verify s) tape ≠ answer)
  have each (s : Seed) : 9 * perSeed s ≤ sizes + (if wrong s then 9 * sizes else 0) := by
    by_cases hw : wrong s
    · rw [ite_eq_left hw]
      exact (Nat.mul_le_mul_left 9 (event_bound _)).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hw, Nat.add_zero]
      have hTruth (x : Transcript outer) : parityBit (verify s) x = truth x := by
        by_contra hx
        exact hw ⟨x, hx⟩
      cases ha : answer with
      | false =>
        have hn (x : Transcript outer) : parityBit (verify s) x = false := by
          rw [hTruth]
          cases hx : truth x with
          | false => rfl
          | true => have hh := correct.mpr ⟨x, hx⟩; rw [ha] at hh; cases hh
        simp only [perSeed, ha, trials_all_false _ hn, ne_eq, not_true_eq_false, eventCount, Finset.filter_false, Finset.card_empty,
          Nat.mul_zero, Nat.zero_le]
      | true =>
        obtain ⟨x, hx⟩ := correct.mp ha
        have hs := two_trials_failure (verify s) ⟨x, (hTruth x).trans hx⟩
        simpa only [perSeed, ha, ne_eq, Bool.not_eq_true] using hs
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset Seed)) => each s)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hw : (∑ s, if wrong s then 9 * sizes else 0) = (9 * eventCount Seed wrong) * sizes := by
    calc
      _ = ∑ s, indicator (wrong s) 1 * (9 * sizes) := Finset.sum_congr rfl fun s _ => by
        by_cases h : wrong s <;> simp [indicator, h]
      _ = _ := by rw [← Finset.sum_mul, sum_indicator]; ac_rfl
  rw [hw] at hsum
  have hs : 9 * (∑ s, perSeed s) ≤ 2 * (Fintype.card Seed * sizes) := by
    have hb := Nat.mul_le_mul_right sizes hbad
    change 9 * eventCount Seed wrong * sizes ≤ Fintype.card Seed * sizes at hb
    change 9 * (∑ s, perSeed s) ≤ Fintype.card Seed * sizes + 9 * eventCount Seed wrong * sizes at hsum
    omega
  change 3 * eventCount (Seed × DoubleTape outer) (fun tape => repeatedExistential (verify tape.1) tape.2 ≠ answer) ≤ _
  rw [event_slices (fun seed tape => repeatedExistential (verify seed) tape ≠ answer), Fintype.card_prod]
  change 3 * (∑ s, perSeed s) ≤ Fintype.card Seed * sizes
  omega

end NPOracle.TodaExistential
