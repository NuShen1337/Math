import Theoretical.Hierarchy.Advice.StrictMajorityTMModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.StrictMajorityTM

open Turing StateTransition ThresholdEncoding

private abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) time)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {m n : Nat} (first : RunsIn a b m) (next : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

private theorem widen {a b : Cfg} {m n : Nat} (run : RunsIn a b m) (h : m ≤ n) : RunsIn a b n := by
  obtain ⟨run⟩ := run
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans h⟩⟩

local macro "majority_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, popToken, reset, config, Function.update] <;>
    congr 2 <;> funext k <;> cases k <;> rfl)

private theorem header_true (source markers : List Bool) :
    machine.step (config (some .header) false (true :: source) markers []) =
      some (config (some .header) false source (true :: markers) []) := by majority_step

private theorem header_delimiter (source markers : List Bool) :
    machine.step (config (some .header) false (false :: source) markers []) =
      some (config (some .scan) false source markers []) := by majority_step

private theorem header_end (markers : List Bool) :
    machine.step (config (some .header) false [] markers []) =
      some (config (some .clear) false [] markers []) := by majority_step

private theorem scan_false (flag : Bool) (source markers : List Bool) :
    machine.step (config (some .scan) flag (false :: source) markers []) =
      some (config (some .scan) flag source markers []) := by majority_step

private theorem scan_true (flag : Bool) (source markers : List Bool) :
    machine.step (config (some .scan) flag (true :: source) (true :: markers) []) =
      some (config (some .scan) flag source markers []) := by majority_step

private theorem scan_extra (flag : Bool) (source : List Bool) :
    machine.step (config (some .scan) flag (true :: source) [] []) =
      some (config (some .scan) true source [] []) := by majority_step

private theorem scan_end (flag : Bool) (markers : List Bool) :
    machine.step (config (some .scan) flag [] markers []) =
      some (config (some .clear) flag [] markers []) := by majority_step

private theorem clear_one (flag bit : Bool) (markers : List Bool) :
    machine.step (config (some .clear) flag [] (bit :: markers) []) =
      some (config (some .clear) flag [] markers []) := by majority_step

private theorem clear_final (flag : Bool) :
    machine.step (config (some .clear) flag [] [] []) = some (config none false [] [] [flag]) := by majority_step

private theorem run_clear (flag : Bool) (markers : List Bool) :
    RunsIn (config (some .clear) flag [] markers []) (config none false [] [] [flag]) (markers.length + 1) := by
  induction markers with
  | nil => exact one (clear_final flag)
  | cons b markers ih =>
    have h := thenRun (one (clear_one flag b markers)) ih
    simpa only [List.length_cons, Nat.add_comm 1 (markers.length + 1)] using h

private theorem run_scan (responses : List Bool) (remaining : Nat) (flag : Bool) :
    RunsIn (config (some .scan) flag responses (List.replicate remaining true) [])
      (config none false [] [] [flag || decide (remaining < responses.count true)]) (responses.length + remaining + 2) := by
  induction responses generalizing remaining flag with
  | nil =>
    have h := thenRun (one (scan_end flag _)) (run_clear flag (List.replicate remaining true))
    simpa only [List.count_nil, Nat.not_lt_zero, decide_false, Bool.or_false, List.length_nil, Nat.zero_add,
      List.length_replicate, Nat.add_comm 1 (remaining + 1), Nat.add_assoc] using h
  | cons bit responses ih =>
    cases bit
    · have h := thenRun (one (scan_false flag responses (List.replicate remaining true))) (ih remaining flag)
      have hc : (false :: responses).count true = responses.count true := List.count_cons_of_ne (by decide)
      simpa only [hc, List.length_cons, show 1 + (responses.length + remaining + 2) =
        responses.length + 1 + remaining + 2 by omega] using h
    · cases remaining with
      | zero =>
        have h := thenRun (one (scan_extra flag responses)) (ih 0 true)
        have hc : (true :: responses).count true = responses.count true + 1 := List.count_cons_self
        simp only [Bool.true_or, Nat.add_zero] at h
        simp only [List.length_cons, hc, Nat.zero_lt_succ, decide_true, Bool.or_true]
        exact widen h (by omega)
      | succ n =>
        have h := thenRun (one (scan_true flag responses (List.replicate n true))) (ih n flag)
        have hc : (true :: responses).count true = responses.count true + 1 := List.count_cons_self
        simp only [List.replicate_succ, hc, Nat.succ_lt_succ_iff]
        exact widen h (by simp only [List.length_cons]; omega)

private theorem run_header (r seen : Nat) (responses : List Bool) :
    RunsIn (config (some .header) false (unary r ++ responses) (List.replicate seen true) [])
      (config (some .scan) false responses (List.replicate (r + seen) true) []) (r + 1) := by
  induction r generalizing seen with
  | zero =>
    simpa only [unary, List.replicate_zero, List.nil_append, List.singleton_append, Nat.zero_add] using
      one (header_delimiter responses (List.replicate seen true))
  | succ r ih =>
    have head := one (header_true (unary r ++ responses) (List.replicate seen true))
    have step := ih (seen + 1)
    have hsum : r + (seen + 1) = r + 1 + seen := by omega
    rw [hsum, List.replicate_succ] at step
    have h := thenRun head step
    simpa only [unary, List.replicate_succ, List.cons_append, List.append_assoc, Nat.add_comm 1 (r + 1)] using h

private theorem run_unterminated (count seen : Nat) :
    RunsIn (config (some .header) false (List.replicate count true) (List.replicate seen true) [])
      (config none false [] [] [false]) (2 * count + seen + 2) := by
  induction count generalizing seen with
  | zero =>
    have h := thenRun (one (header_end (List.replicate seen true))) (run_clear false (List.replicate seen true))
    exact widen h (by simp only [List.length_replicate]; omega)
  | succ count ih =>
    have head := one (header_true (List.replicate count true) (List.replicate seen true))
    have tail := ih (seen + 1)
    rw [List.replicate_succ] at tail
    have h := thenRun head tail
    rw [List.replicate_succ]
    exact widen h (by omega)

private theorem input_cfg (bits : List Bool) :
    initList machine bits = config (some .header) false bits [] [] := by
  unfold initList config machine
  congr
  funext k
  cases k <;> rfl

private theorem output_cfg (bit : Bool) :
    haltList machine [bit] = config none false [] [] [bit] := by
  unfold haltList config machine
  congr
  funext k
  cases k <;> rfl

private theorem unterminated {bits : List Bool} (h : readUnary bits = none) : bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · cases h
    · have hr : readUnary rest = none := by cases hx : readUnary rest <;> simp [readUnary, hx] at h ⊢
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (ih hr)

/-- The same finite stack machine handles all bit strings. A missing unary
delimiter is rejected. Both paths clear every work stack and halt with
one Boolean output in genuine linear time. -/
theorem majority_machine_clock (input : List Bool) :
    Nonempty (TM2OutputsInTime machine input (some (output input)) (clock.eval input.length)) := by
  cases hr : readUnary input with
  | none =>
    have hi := unterminated hr
    have run := run_unterminated input.length 0
    have hclock : 2 * input.length + 0 + 2 ≤ clock.eval input.length := by
      unfold clock
      simp
    change RunsIn (initList machine input) (haltList machine (output input)) _
    have hanswer : output input = [false] := by simp [output, hr]
    rw [hanswer, input_cfg]
    have hrun : RunsIn (config (some .header) false input [] []) (config none false [] [] [false]) (clock.eval input.length) :=
      widen (by simpa only [← hi, List.replicate_zero] using run) hclock
    exact (output_cfg false).symm ▸ hrun
  | some pair =>
    obtain ⟨r, replies⟩ := pair
    have hi := readUnary_prefix hr
    have hlen := congrArg List.length hi
    rw [List.length_append, unary_length] at hlen
    have head := run_header r 0 replies
    have tail := run_scan replies r false
    simp only [Nat.add_zero] at head
    have run := thenRun head tail
    have budget : r + 1 + (replies.length + r + 2) ≤ clock.eval input.length := by unfold clock; simp; omega
    change RunsIn (initList machine input) (haltList machine (output input)) _
    have hanswer : output input = [decide (r < replies.count true)] := by simp [output, hr]
    rw [hanswer, input_cfg]
    have hrun : RunsIn (config (some .header) false input [] [])
        (config none false [] [] [decide (r < replies.count true)]) (clock.eval input.length) :=
      widen (by simpa only [← hi, Bool.false_or, List.replicate_zero] using run) budget
    exact (output_cfg (decide (r < replies.count true))).symm ▸ hrun

noncomputable def generator : SATQueryCertificate.Generator where
  machine := machine
  inputBool := rfl
  outputBool := rfl
  generate := output
  clock := clock
  runs := majority_machine_clock

theorem generator_on_threshold (k : Nat) (answers : List Bool) :
    generator.generate (unary k ++ answers) = [decide (k < answers.count true)] := by
  simp only [generator, output, readUnary_encode]

end NPOracle.StrictMajorityTM
