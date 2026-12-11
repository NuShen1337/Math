import Theoretical.Machines.SAT.RawSATBatchRepeatModel
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Hierarchy.Advice.OracleAmplification

open scoped BigOperators

namespace NPOracle.RawSATBatch

open BatchAdvice StateTransition

private theorem count_bits_sum {n : Nat} (bits : Fin n → Bool) :
    countBits bits = ∑ i, indicator (bits i = true) 1 := by
  classical
  rw [countBits, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : bits i = true <;> simp [indicator, h]

theorem repeat_output {Tape : Type} {slots : Nat} (sim : RawSimulator Tape slots) (k : Nat)
    (word : List Bool) (tapes : Fin (2 * k) → Tape) (oracle : List Bool → Bool) :
    (sim.repeat k).output word tapes (fun i => oracle ((sim.repeat k).query word tapes i)) =
      decide (k < countBits (fun copy => sim.output word (tapes copy) (fun i => oracle (sim.query word (tapes copy) i)))) := by
  simp only [RawSimulator.repeat, Equiv.symm_apply_apply]

private theorem majority_wrong_implies_half {Tape : Type} {k : Nat} (decideTape : Tape → Bool)
    (truth : Bool) (tapes : Fin (2 * k) → Tape)
    (h : decide (k < countBits (fun i => decideTape (tapes i))) ≠ truth) :
    k ≤ repetitionErrors (fun tape => decideTape tape ≠ truth) tapes := by
  have hcount : countBits (fun i => decideTape (tapes i)) = repetitionErrors (fun tape => decideTape tape = true) tapes :=
    count_bits_sum _
  cases truth with
  | false =>
    have hlt : k < countBits (fun i => decideTape (tapes i)) := of_decide_eq_true (Bool.eq_true_of_ne_false h)
    have hb : (fun tape => decideTape tape ≠ false) = (fun tape => decideTape tape = true) :=
      funext fun tape => propext (by cases decideTape tape <;> simp)
    rw [hb, ← hcount]
    exact hlt.le
  | true =>
    have hle : countBits (fun i => decideTape (tapes i)) ≤ k := Nat.le_of_not_gt (of_decide_eq_false (Bool.eq_false_of_ne_true h))
    have htotal : countBits (fun i => decideTape (tapes i)) + repetitionErrors (fun tape => decideTape tape ≠ true) tapes = 2 * k := by
      rw [count_bits_sum, repetitionErrors, ← Finset.sum_add_distrib]
      have hi (i : Fin (2 * k)) : indicator (decideTape (tapes i) = true) 1 + indicator (decideTape (tapes i) ≠ true) 1 = 1 := by
        by_cases h : decideTape (tapes i) = true <;> simp [indicator, h]
      calc
        _ = ∑ _ : Fin (2 * k), (1 : Nat) := Finset.sum_congr rfl (fun i _ => hi i)
        _ = _ := by simp
    omega

/-- All repetitions use independent random tape blocks and parallel SAT
queries. A tie rejects, and an erroneous majority requires at least half
the repetitions to err. -/
theorem repeat_output_error {Tape : Type} [Fintype Tape] {slots : Nat} (sim : RawSimulator Tape slots)
    (word : List Bool) (truth : Bool) (k : Nat) (oracle : List Bool → Bool)
    (herror : 3 * eventCount Tape (fun tape => sim.output word tape (fun i => oracle (sim.query word tape i)) ≠ truth) ≤
      Fintype.card Tape) :
    (eventCount (Fin (2 * k) → Tape) (fun tapes =>
      (sim.repeat k).output word tapes (fun i => oracle ((sim.repeat k).query word tapes i)) ≠ truth) : ℝ) ≤
      (8 / 9 : ℝ) ^ k * Fintype.card (Fin (2 * k) → Tape) := by
  let decideTape (tape : Tape) := sim.output word tape (fun i => oracle (sim.query word tape i))
  let bad (tape : Tape) := decideTape tape ≠ truth
  have hcount : eventCount (Fin (2 * k) → Tape) (fun tapes =>
      (sim.repeat k).output word tapes (fun i => oracle ((sim.repeat k).query word tapes i)) ≠ truth) ≤
      eventCount (Fin (2 * k) → Tape) (fun tapes => k ≤ repetitionErrors bad tapes) := by
    apply eventCount_mono
    intro tapes h
    rw [repeat_output] at h
    exact majority_wrong_implies_half decideTape truth tapes h
  exact (Nat.cast_le.mpr hcount).trans (by simpa using independent_majority_failure bad k herror)

private theorem amplification_copies_bound (budget : Nat) (hb : 0 < budget) :
    (8 / 9 : ℝ) ^ amplificationCopies budget ≤ (budget : ℝ)⁻¹ := by
  have hpow : (budget : ℝ) ≤ (9 / 8 : ℝ) ^ amplificationCopies budget := by
    have h := one_add_mul_le_pow (a := (1 / 8 : ℝ)) (by norm_num : (-2 : ℝ) ≤ 1 / 8) (amplificationCopies budget)
    unfold amplificationCopies at h ⊢
    norm_num at h
    linarith
  have hp : (0 : ℝ) < budget := by exact_mod_cast hb
  have he : (8 / 9 : ℝ) ^ amplificationCopies budget = ((9 / 8 : ℝ) ^ amplificationCopies budget)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [he]
  exact inv_anti₀ hp hpow

theorem repeat_output_budget {Tape : Type} [Fintype Tape] {slots : Nat} (sim : RawSimulator Tape slots)
    (word : List Bool) (truth : Bool) (budget : Nat) (hb : 0 < budget) (oracle : List Bool → Bool)
    (herror : 3 * eventCount Tape (fun tape => sim.output word tape (fun i => oracle (sim.query word tape i)) ≠ truth) ≤
      Fintype.card Tape) :
    let k := amplificationCopies budget
    eventCount (Fin (2 * k) → Tape) (fun tapes =>
      (sim.repeat k).output word tapes (fun i => oracle ((sim.repeat k).query word tapes i)) ≠ truth) ≤
      Fintype.card (Fin (2 * k) → Tape) / budget := by
  let k := amplificationCopies budget
  let count := eventCount (Fin (2 * k) → Tape) (fun tapes =>
    (sim.repeat k).output word tapes (fun i => oracle ((sim.repeat k).query word tapes i)) ≠ truth)
  let total := Fintype.card (Fin (2 * k) → Tape)
  have h := (repeat_output_error sim word truth k oracle herror).trans
    (mul_le_mul_of_nonneg_right (amplification_copies_bound budget hb) (Nat.cast_nonneg total))
  have he : (count : ℝ) * budget ≤ (total : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < budget)).mp
    rwa [div_eq_mul_inv, mul_comm]
  exact (Nat.le_div_iff_mul_le hb).mpr (by exact_mod_cast he)

end NPOracle.RawSATBatch
