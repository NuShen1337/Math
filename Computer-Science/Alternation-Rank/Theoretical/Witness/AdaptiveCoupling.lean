import Theoretical.Witness.WitnessProbability
import Paper.DecisionModel
import Theoretical.Quantum.CoherentModel

namespace NPOracle

theorem WitnessQuestion.answer_eq_of_observation {labels marks : Nat}
    {active : Fin labels → Prop} {z z₀ : Witnesses labels marks}
    (h : ∀ i, active i → z i = z₀ i) (q : WitnessQuestion labels marks) :
    q.answer active z = q.answer active z₀ := by
  classical
  have hO : Marked active z = Marked active z₀ :=
    funext fun a => propext ((observation_iff_active_agreement active z z₀).mpr h a)
  apply Bool.eq_iff_iff.mpr
  cases q <;> simp only [WitnessQuestion.answer, WitnessQuestion.truth, decide_eq_true_eq, hO]
  all_goals exact ⟨fun hp => decide_eq_true hp, fun hc => of_decide_eq_true hc⟩

namespace OracleDecision

variable {Address Outcome : Type}

theorem eq_of_agree_trace (tree : OracleDecision Address Outcome)
    (original simulated : Address → Bool)
    (h : ∀ a ∈ tree.trace original, original a = simulated a) :
    tree.eval original = tree.eval simulated := by
  induction tree with
  | result => rfl
  | ask a next ih =>
    have h₀ := h a List.mem_cons_self
    simp only [eval]
    rw [← h₀]
    apply ih
    intro u hu
    exact h u (List.mem_cons_of_mem _ hu)

end OracleDecision

private theorem eventCount_or_le {Ω : Type} [Fintype Ω] (P Q : Ω → Prop) :
    eventCount Ω (fun z => P z ∨ Q z) ≤ eventCount Ω P + eventCount Ω Q := by
  classical
  let events (R : Ω → Prop) :=
    @Finset.filter Ω R (fun _ => Classical.propDecidable _) Finset.univ
  have he : events (fun z => P z ∨ Q z) = events P ∪ events Q := by
    ext z
    simp [events]
  change (events (fun z => P z ∨ Q z)).card ≤ (events P).card + (events Q).card
  rw [he]
  exact Finset.card_union_le _ _

theorem weighted_list_union {Ω Address : Type} [Fintype Ω] (xs : List Address)
    (P : Ω → Address → Prop) (scale : Nat) (cost : Address → Nat)
    (hit : ∀ a ∈ xs, scale * eventCount Ω (fun z => P z a) ≤ cost a * Fintype.card Ω) :
    scale * eventCount Ω (fun z => ∃ a ∈ xs, P z a) ≤ (xs.map cost).sum * Fintype.card Ω := by
  induction xs with
  | nil => simp [eventCount]
  | cons a xs ih =>
    have hone := hit a List.mem_cons_self
    have hrest := ih (fun u hu => hit u (List.mem_cons_of_mem _ hu))
    have hor := eventCount_or_le (fun z => P z a) (fun z => ∃ u ∈ xs, P z u)
    have he : (fun z => ∃ u ∈ a :: xs, P z u) = fun z => P z a ∨ ∃ u ∈ xs, P z u := by
      funext z
      apply propext
      constructor
      · rintro ⟨u, hmem, hp⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inl hp
        · exact Or.inr ⟨u, hmem, hp⟩
      · rintro (hp | ⟨u, hu, hp⟩)
        · exact ⟨a, List.mem_cons_self, hp⟩
        · exact ⟨u, List.mem_cons_of_mem _ hu, hp⟩
    rw [he]
    calc
      _ ≤ scale * (eventCount Ω (fun z => P z a) +
          eventCount Ω (fun z => ∃ u ∈ xs, P z u)) := Nat.mul_le_mul_left _ hor
      _ ≤ _ := by
        simp only [Nat.mul_add, List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add hone hrest

/-- Couple on the actual trace. Simulated addresses after a mismatch do not enter the bound. -/
theorem adaptive_coupling {Ω Address Outcome : Type} [Fintype Ω]
    (tree : OracleDecision Address Outcome) (original : Address → Bool)
    (simulate : Ω → Address → Bool) (scale : Nat) (cost : Address → Nat)
    (h : ∀ a ∈ tree.trace original,
      scale * eventCount Ω (fun z => original a ≠ simulate z a) ≤ cost a * Fintype.card Ω) :
    scale * eventCount Ω (fun z => tree.eval original ≠ tree.eval (simulate z)) ≤
      ((tree.trace original).map cost).sum * Fintype.card Ω := by
  have hc (z : Ω) (he : tree.eval original ≠ tree.eval (simulate z)) :
      ∃ a ∈ tree.trace original, original a ≠ simulate z a := by
    apply Classical.byContradiction
    intro hn
    apply he
    apply tree.eq_of_agree_trace
    intro a ha
    exact Classical.byContradiction (fun hne => hn ⟨a, ha, hne⟩)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (eventCount_mono hc))
    (weighted_list_union (tree.trace original) _ scale cost h)

/-- A full-answer simulation costs at most the sum of the pointwise error
bounds on the exact run. Each transition can use the entire answer. -/
theorem adaptive_full_answer_coupling {Ω Address Answer State : Type} [Fintype Ω]
    (initial : State) (query : Nat → State → Address) (next : Nat → State → Answer → State)
    (exactAnswer : Address → Answer) (simulate : Nat → Ω → Address → Answer) (rounds scale : Nat)
    (cost : Fin rounds → Nat)
    (bound : ∀ t : Fin rounds, ∀ a,
      scale * eventCount Ω (fun z => simulate t z a ≠ exactAnswer a) ≤ cost t * Fintype.card Ω) :
    scale * eventCount Ω (fun z =>
      runPrefix (fun t z s => next t s (simulate t z (query t s))) (fun _ => initial) rounds z ≠
        runPrefix (fun t (_ : Unit) s => next t s (exactAnswer (query t s)))
          (fun _ => initial) rounds ()) ≤ ((List.finRange rounds).map cost).sum * Fintype.card Ω := by
  let realRun := runPrefix (fun t (_ : Unit) s => next t s (exactAnswer (query t s))) (fun _ => initial)
  let simulatedRun := runPrefix (fun t z s => next t s (simulate t z (query t s))) (fun _ => initial)
  let failure (z : Ω) (t : Fin rounds) :=
    simulate t z (query t (realRun t ())) ≠ exactAnswer (query t (realRun t ()))
  have same (z : Ω) (n : Nat)
      (h : ∀ t : Nat, ∀ ht : t < rounds, t < n → ¬ failure z ⟨t, ht⟩)
      (hn : n ≤ rounds) : simulatedRun n z = realRun n () := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hprev := ih (fun t ht ht' => h t ht (Nat.lt_succ_of_lt ht')) (by omega)
      have hanswer := Classical.not_not.mp (h n (by omega) (Nat.lt_succ_self n))
      change simulate n z (query n (realRun n ())) = exactAnswer (query n (realRun n ())) at hanswer
      change next n (simulatedRun n z) (simulate n z (query n (simulatedRun n z))) =
        next n (realRun n ()) (exactAnswer (query n (realRun n ())))
      rw [hprev, hanswer]
  have subset (z : Ω) (hne : simulatedRun rounds z ≠ realRun rounds ()) :
      ∃ t ∈ List.finRange rounds, failure z t := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    exact same z rounds (fun t ht _ hbad => hnone ⟨⟨t, ht⟩, by simp, hbad⟩) le_rfl
  exact (Nat.mul_le_mul_left scale (eventCount_mono subset)).trans
    (weighted_list_union (List.finRange rounds) failure scale cost (fun t _ => bound t _))

theorem WitnessQuestion.monotone_answer_of_le {labels marks : Nat} {S : Type}
    {le : S → S → Prop} (htrans : ∀ {F H J}, le F H → le H J → le F J)
    (active : S → Fin labels → Prop) {F H : S} (hFH : le F H) (z : Witnesses labels marks)
    (q : WitnessQuestion labels marks) (h : q.monotoneAnswer le active F z = true) :
    q.monotoneAnswer le active H z = true := by
  classical
  cases q with
  | member => exact h
  | nondet =>
    apply decide_eq_true
    exact envelope_monotone (le := le) htrans hFH (of_decide_eq_true h)

private theorem bool_mismatch_has_proof {P Q : Prop} (h : Q → P)
    (hne : @decide P (Classical.propDecidable _) ≠ @decide Q (Classical.propDecidable _)) :
    P ∧ ¬ Q := by
  classical
  constructor
  · by_contra hn
    exact hne (by simp only [decide_eq_false hn, decide_eq_false (mt h hn)])
  · intro hQ
    exact hne (by simp only [decide_eq_true (h hQ), decide_eq_true hQ])

theorem witness_question_conditional_error {labels marks : Nat} {S : Type}
    {le : S → S → Prop} (hrefl : ∀ F, le F F)
    {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks) (q : WitnessQuestion labels marks) :
    marks * eventCount (ObservedWitnesses (active F) z₀)
      (fun z => q.answer (active F) z₀ ≠ q.monotoneAnswer le active F z.val)
      ≤ q.cost * Fintype.card (ObservedWitnesses (active F) z₀) := by
  classical
  let Ω := ObservedWitnesses (active F) z₀
  cases q with
  | member a =>
    have hc := observed_collision_card (active F) z₀ a
    rw [← eventCount_card, Nat.card_eq_fintype_card] at hc
    have hsub : eventCount Ω (fun z => (WitnessQuestion.member a).answer (active F) z₀ ≠
          (WitnessQuestion.member a).monotoneAnswer le active F z.val) ≤
        eventCount Ω (fun z => NewlyMarked (active F) z.val a) := by
      apply eventCount_mono
      intro z h
      have he := (observation_iff_active_agreement _ _ _).mpr z.property a
      have hdir (hz : Marked (active F) z₀ a) : z.val a.1 = a.2 := (he.mpr hz).2
      have hh := bool_mismatch_has_proof (P := z.val a.1 = a.2) (Q := Marked (active F) z₀ a)
        hdir h.symm
      exact ⟨fun ha => hh.2 (he.mp ⟨ha, hh.1⟩), hh.1⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ hsub) (by simpa [WitnessQuestion.cost] using hc)
  | nondet branches maxTests bounded =>
    let P := BranchQuery branches (Marked (active F) z₀)
    let sim (z : Ω) := SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z.val)) F
    have hdir (z : Ω) (h : sim z) : P := by
      obtain ⟨br, hbr, ha⟩ := envelope_minorant hrefl h
      exact ⟨br, hbr, fun a ha' =>
        ((observation_iff_active_agreement _ _ _).mpr z.property a.1).symm.trans (ha a ha')⟩
    by_cases hp : P
    · obtain ⟨br, hbr, ha⟩ := hp
      have hbound := hidden_witness_conditional_mismatch (le := le) (active := active)
        hm F z₀ branches br hbr ha
      rw [← eventCount_card, Nat.card_eq_fintype_card] at hbound
      have hsub : eventCount Ω (fun z => (WitnessQuestion.nondet branches maxTests bounded).answer
            (active F) z₀ ≠ (WitnessQuestion.nondet branches maxTests bounded).monotoneAnswer le active F z.val) ≤
          eventCount Ω (fun z => ¬ sim z) :=
        eventCount_mono fun z h => (bool_mismatch_has_proof (hdir z) h).2
      change _ ≤ maxTests * Fintype.card Ω
      exact Nat.le_trans (Nat.mul_le_mul_left _ hsub)
        (Nat.le_trans hbound (Nat.mul_le_mul_right _ (bounded br hbr)))
    · have he : eventCount Ω (fun z => (WitnessQuestion.nondet branches maxTests bounded).answer
            (active F) z₀ ≠ (WitnessQuestion.nondet branches maxTests bounded).monotoneAnswer le active F z.val) ≤
          eventCount Ω (fun _ => False) :=
        eventCount_mono fun z h => hp (bool_mismatch_has_proof (hdir z) h).1
      have hz : eventCount Ω (fun _ => False) = 0 := by simp [eventCount]
      rw [hz] at he
      exact Nat.le_trans (Nat.mul_le_mul_left _ he) (by simp)

/-- The classical simulation preserves an adaptive run except on the coupled event.
The trace charges one per direct query and the test budget per NP oracle query. -/
theorem classical_hidden_witness_coupling {labels marks : Nat} {S Outcome : Type}
    {le : S → S → Prop} (hrefl : ∀ F, le F F)
    {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks)
    (tree : OracleDecision (WitnessQuestion labels marks) Outcome) :
    let original := fun q : WitnessQuestion labels marks => q.answer (active F) z₀
    marks * eventCount (ObservedWitnesses (active F) z₀)
      (fun z => tree.eval original ≠ tree.eval (fun q => q.monotoneAnswer le active F z.val)) ≤
      ((tree.trace original).map WitnessQuestion.cost).sum *
        Fintype.card (ObservedWitnesses (active F) z₀) := by
  exact adaptive_coupling tree _ _ marks WitnessQuestion.cost
    (fun q _ => witness_question_conditional_error (le := le) (active := active) hrefl hm F z₀ q)

end NPOracle
