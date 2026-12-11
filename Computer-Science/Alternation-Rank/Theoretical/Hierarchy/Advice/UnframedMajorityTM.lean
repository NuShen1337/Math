import Theoretical.Hierarchy.Advice.UnframedMajorityTMModel

namespace NPOracle.UnframedMajorityTM

open Turing StateTransition

private abbrev RunsIn (a b : Cfg) (time : Nat) := Nonempty (EvalsToInTime machine.step a (some b) time)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {m n : Nat} (first : RunsIn a b m) (next : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

private theorem widen {a b : Cfg} {m n : Nat} (run : RunsIn a b m) (h : m ≤ n) : RunsIn a b n := by
  obtain ⟨run⟩ := run
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans h⟩⟩

local macro "balance_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, popToken, cancelOrRecord, jump,
    config, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem scan_true_pop (b : Bool) (source positives negatives : List Bool) :
    machine.step (config (some .scan) false (true :: source) positives (b :: negatives) []) =
      some (config (some .scan) false source positives negatives []) := by balance_step

private theorem scan_true_push (source positives : List Bool) :
    machine.step (config (some .scan) false (true :: source) positives [] []) =
      some (config (some .scan) false source (true :: positives) [] []) := by balance_step

private theorem scan_false_pop (b : Bool) (source positives negatives : List Bool) :
    machine.step (config (some .scan) false (false :: source) (b :: positives) negatives []) =
      some (config (some .scan) false source positives negatives []) := by balance_step

private theorem scan_false_push (source negatives : List Bool) :
    machine.step (config (some .scan) false (false :: source) [] negatives []) =
      some (config (some .scan) false source [] (true :: negatives) []) := by balance_step

private theorem scan_end (positives negatives : List Bool) :
    machine.step (config (some .scan) false [] positives negatives []) =
      some (config (some .clear) positives.head?.isSome [] positives negatives []) := by
  cases positives <;> balance_step

private theorem clear_positive (b flag : Bool) (positives negatives : List Bool) :
    machine.step (config (some .clear) flag [] (b :: positives) negatives []) =
      some (config (some .clear) flag [] positives negatives []) := by balance_step

private theorem clear_negative (b flag : Bool) (negatives : List Bool) :
    machine.step (config (some .clear) flag [] [] (b :: negatives) []) =
      some (config (some .clear) flag [] [] negatives []) := by balance_step

private theorem clear_final (flag : Bool) :
    machine.step (config (some .clear) flag [] [] [] []) = some (config none false [] [] [] [flag]) := by balance_step

private theorem run_clear_negatives (flag : Bool) (negatives : List Bool) :
    RunsIn (config (some .clear) flag [] [] negatives []) (config none false [] [] [] [flag]) (negatives.length + 1) := by
  induction negatives with
  | nil => exact one (clear_final flag)
  | cons b rest ih => exact widen (thenRun (one (clear_negative b flag rest)) ih) (by simp only [List.length_cons]; omega)

private theorem run_clear (flag : Bool) (positives negatives : List Bool) :
    RunsIn (config (some .clear) flag [] positives negatives []) (config none false [] [] [] [flag])
      (positives.length + negatives.length + 1) := by
  induction positives with
  | nil => simpa only [List.length_nil, Nat.zero_add] using run_clear_negatives flag negatives
  | cons b rest ih => exact widen (thenRun (one (clear_positive b flag rest negatives)) ih) (by simp only [List.length_cons]; omega)

private theorem count_other {b : Bool} (bits : List Bool) : (b :: bits).count (!b) = bits.count (!b) :=
  List.count_cons_of_ne (by cases b <;> decide)

private theorem run_scan (input : List Bool) (pos neg : Nat) (one_side : pos = 0 ∨ neg = 0) :
    RunsIn (config (some .scan) false input (List.replicate pos true) (List.replicate neg true) [])
      (config none false [] [] [] [decide (neg + input.count false < pos + input.count true)]) (2 * input.length + pos + neg + 2) := by
  induction input generalizing pos neg with
  | nil =>
    let ps := List.replicate pos true
    let ns := List.replicate neg true
    have h := thenRun (one (scan_end ps ns)) (run_clear ps.head?.isSome ps ns)
    have flag : ps.head?.isSome = decide (neg < pos) := by
      cases pos with
      | zero => simp [ps]
      | succ n =>
        have hn : neg = 0 := one_side.resolve_left (by omega)
        simp [hn, ps, List.replicate_succ]
    rw [flag] at h
    exact widen h (by simp only [ps, ns, List.length_replicate, List.length_nil]; omega)
  | cons bit rest ih =>
    cases bit
    · have htrue : (false :: rest).count true = rest.count true := count_other rest (b := false)
      have hfalse : (false :: rest).count false = rest.count false + 1 := List.count_cons_self
      simp only [htrue, hfalse]
      cases pos with
      | zero =>
        have next := ih 0 (neg + 1) (.inl rfl)
        rw [List.replicate_succ] at next
        have run := thenRun (one (scan_false_push rest (List.replicate neg true))) next
        have hcut : neg + 1 + rest.count false = neg + (rest.count false + 1) := by omega
        rw [hcut] at run
        exact widen run (by simp only [List.length_cons]; omega)
      | succ pos =>
        have hz : neg = 0 := one_side.resolve_left (by omega)
        have next := ih pos neg (.inr hz)
        have run := thenRun (one (scan_false_pop true rest (List.replicate pos true) (List.replicate neg true))) next
        have cutoff : (neg + rest.count false < pos + rest.count true) ↔
            neg + (rest.count false + 1) < pos + 1 + rest.count true := by omega
        rw [show decide (neg + rest.count false < pos + rest.count true) =
          decide (neg + (rest.count false + 1) < pos + 1 + rest.count true) from
            Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using cutoff)] at run
        exact widen run (by simp only [List.length_cons]; omega)
    · have hfalse : (true :: rest).count false = rest.count false := count_other rest (b := true)
      have htrue : (true :: rest).count true = rest.count true + 1 := List.count_cons_self
      simp only [hfalse, htrue]
      cases neg with
      | zero =>
        have next := ih (pos + 1) 0 (.inr rfl)
        rw [List.replicate_succ] at next
        have run := thenRun (one (scan_true_push rest (List.replicate pos true))) next
        have hcut : pos + 1 + rest.count true = pos + (rest.count true + 1) := by omega
        rw [hcut] at run
        exact widen run (by simp only [List.length_cons]; omega)
      | succ neg =>
        have hz : pos = 0 := one_side.resolve_right (by omega)
        have next := ih pos neg (.inl hz)
        have run := thenRun (one (scan_true_pop true rest (List.replicate pos true) (List.replicate neg true))) next
        have cutoff : (neg + rest.count false < pos + rest.count true) ↔
            neg + 1 + rest.count false < pos + (rest.count true + 1) := by omega
        rw [show decide (neg + rest.count false < pos + rest.count true) =
          decide (neg + 1 + rest.count false < pos + (rest.count true + 1)) from
            Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using cutoff)] at run
        exact widen run (by simp only [List.length_cons]; omega)

private theorem input_cfg (bits : List Bool) : initList machine bits = config (some .scan) false bits [] [] [] := by
  unfold initList config machine
  congr
  funext k
  cases k <;> rfl

private theorem output_cfg (bit : Bool) : haltList machine [bit] = config none false [] [] [] [bit] := by
  unfold haltList config machine
  congr
  funext k
  cases k <;> rfl

/-- On an unframed response stream, the finite TM₂ returns strict majority
and clears every work stack in `2L+2` transitions. -/
theorem unframed_majority_clock (input : List Bool) :
    Nonempty (TM2OutputsInTime machine input (some (output input)) (clock.eval input.length)) := by
  let flag := decide (input.count false < input.count true)
  have h := run_scan input 0 0 (.inl rfl)
  have run : RunsIn (config (some .scan) false input [] [] []) (config none false [] [] [] [flag]) (clock.eval input.length) := by
    simpa only [flag, List.replicate_zero, Nat.zero_add, Nat.add_zero, clock,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using h
  change RunsIn (initList machine input) (haltList machine [flag]) (clock.eval input.length)
  rw [input_cfg]
  exact (output_cfg flag).symm ▸ run

end NPOracle.UnframedMajorityTM
