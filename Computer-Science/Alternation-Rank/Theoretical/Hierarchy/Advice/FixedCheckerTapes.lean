import Theoretical.Hierarchy.Advice.CertifiedOracleChecker

open scoped BigOperators

namespace NPOracle.OracleDecision

private theorem all_tapes_count {Tape : Type} [Fintype Tape] (bad : Tape → Prop) (k : Nat) :
    eventCount (Fin k → Tape) (fun tapes => ∀ i, bad (tapes i)) = eventCount Tape bad ^ k := by
  let e : {tapes : Fin k → Tape // ∀ i, bad (tapes i)} ≃ (Fin k → {tape : Tape // bad tape}) :=
    { toFun := fun tapes i => ⟨tapes.val i, tapes.property i⟩
      invFun := fun tapes => ⟨fun i => (tapes i).val, fun i => (tapes i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin, ← eventCount_card]

private theorem count_finite_union {Tape I : Type} [Fintype Tape] [Fintype I] (bad : I → Tape → Prop) :
    eventCount Tape (fun tape => ∃ i, bad i tape) ≤ ∑ i, eventCount Tape (bad i) := by
  classical
  let fiber (i : I) : Finset Tape :=
    @Finset.filter Tape (bad i) (fun _ => Classical.propDecidable _) Finset.univ
  have h : @Finset.filter Tape (fun tape => ∃ i, bad i tape) (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ : Finset I).biUnion fiber := by
    ext tape
    simp [fiber]
  unfold eventCount
  rw [h]
  exact Finset.card_biUnion_le

/-- Union bound for a claimant selected after all independent tapes
are exposed. Each indexed event has density at most one over rate. -/
theorem repeated_union {Tape I : Type} [Fintype Tape] [Fintype I]
    (rate k : Nat) (bad : I → Tape → Prop)
    (h : ∀ i, rate * eventCount Tape (bad i) ≤ Fintype.card Tape) :
    rate ^ k * eventCount (Fin k → Tape) (fun ts => ∃ i, ∀ j, bad i (ts j)) ≤
      Fintype.card I * Fintype.card Tape ^ k := by
  let n := Fintype.card Tape
  let badAll (i : I) (tapes : Fin k → Tape) := ∀ j, bad i (tapes j)
  calc
    _ ≤ rate ^ k * ∑ i, eventCount (Fin k → Tape) (badAll i) :=
      Nat.mul_le_mul_left _ (count_finite_union badAll)
    _ = ∑ i, (rate * eventCount Tape (bad i)) ^ k := by
      rw [Finset.mul_sum]
      simp only [badAll, all_tapes_count, mul_pow]
    _ ≤ ∑ _ : I, n ^ k :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) _
    _ = _ := by simp [n]

/-- A single logarithmic-size list of tapes defeats each of the indexed
bad events, provided no one event occupies more than half the tape space. -/
theorem fixed_tapes_avoid {Tape I : Type} [Fintype Tape] [Nonempty Tape] [Fintype I]
    (k : Nat) (hsize : Fintype.card I < 2 ^ k) (bad : I → Tape → Prop)
    (hhalf : ∀ i, 2 * eventCount Tape (bad i) ≤ Fintype.card Tape) :
    ∃ tapes : Fin k → Tape, ∀ i, ∃ j, ¬ bad i (tapes j) := by
  classical
  let n := Fintype.card Tape
  let badAll (i : I) (tapes : Fin k → Tape) := ∀ j, bad i (tapes j)
  have hn : 0 < n := Fintype.card_pos
  have hcount := repeated_union 2 k bad hhalf
  by_contra! hall
  have he : eventCount (Fin k → Tape) (fun tapes => ∃ i, badAll i tapes) = n ^ k := by
    simp [eventCount, hall, n, badAll]
  rw [he] at hcount
  exact (not_lt_of_ge hcount) (Nat.mul_lt_mul_of_pos_right hsize (pow_pos hn _))

/-- After fixing a short common tape sequence, no nonconflicting advice can
support a wrong initial bit and pass every certified checker run. -/
theorem fixed_tapes_check_advice {Advice Address Witness Tape : Type}
    [Fintype Advice] [Fintype Address] [Fintype Tape] [Nonempty Tape]
    (k : Nat) (hsize : Fintype.card (Advice × Address × Bool) < 2 ^ k)
    (verify : Advice → Address → Bool → Witness → Bool) (truth : Address → Bool)
    (checker : Address → Bool → Tape → OracleDecision Address Bool)
    (hsound : ∀ target (candidate : Address → Bool), candidate target ≠ truth target →
      2 * eventCount Tape (fun tape => (checker target (candidate target) tape).eval candidate = true) ≤
        Fintype.card Tape) :
    ∃ tapes : Fin k → Tape, ∀ a target guess,
      NoConflictingAnswers (verify a) → (∃ witness, verify a target guess witness = true) →
      (∀ j, CertifiedOutput (verify a) (checker target guess (tapes j)) true) → guess = truth target := by
  let bad (p : Advice × Address × Bool) (tape : Tape) :=
    NoConflictingAnswers (verify p.1) ∧ p.2.2 ≠ truth p.2.1 ∧
      (∃ witness, verify p.1 p.2.1 p.2.2 witness = true) ∧
      CertifiedOutput (verify p.1) (checker p.2.1 p.2.2 tape) true
  have hhalf (p : Advice × Address × Bool) : 2 * eventCount Tape (bad p) ≤ Fintype.card Tape := by
    by_cases h : NoConflictingAnswers (verify p.1) ∧ p.2.2 ≠ truth p.2.1 ∧
        (∃ witness, verify p.1 p.2.1 p.2.2 witness = true)
    · obtain ⟨hstrong, hwrong, witness, hw⟩ := h
      have htarget := completed_answer_agrees (verify p.1) hstrong hw
      refine (Nat.mul_le_mul_left _ (eventCount_mono (fun tape ht => ?_))).trans
        (hsound p.2.1 (completedAnswer (verify p.1)) (htarget.trans_ne hwrong))
      simpa only [htarget] using certified_output_agrees (verify p.1) hstrong
        (checker p.2.1 p.2.2 tape) ht.2.2.2
    · have hempty : ∀ tape, ¬ bad p tape := fun _ he => h ⟨he.1, he.2.1, he.2.2.1⟩
      classical
      simp [eventCount, hempty]
  obtain ⟨tapes, htapes⟩ := fixed_tapes_avoid k hsize bad hhalf
  refine ⟨tapes, fun a target guess hstrong hguess hchecker => ?_⟩
  by_contra hwrong
  obtain ⟨j, hbad⟩ := htapes (a, target, guess)
  exact hbad ⟨hstrong, hwrong, hguess, hchecker j⟩

end NPOracle.OracleDecision
