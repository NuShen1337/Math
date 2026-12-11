import Theoretical.Machines.Core.ClockedLayerMarkTMModel
import Theoretical.Machines.Core.ClockedLayerThreshold
import Theoretical.Machines.Core.ClockedTM2Machine

namespace NPOracle.OracleDiagonal.ClockedLayerMarkTM

open Turing NondeterministicTime
open ClockedTM2Budget.Machine (UniformRun)

variable (O : Oracle)

local macro "mark_step" : tactic =>
  `(tactic| simp [step, config, instructions, jump, TM2.step, TM2.stepAux] <;>
    funext k <;> cases k <;> rfl)

private theorem guess_bit (b : Bool) (n : Nat) (rev : Word) :
    step O b (config (some .guess) none (List.replicate (n + 1) true) rev []) =
      some (config (some .guess) none (List.replicate n true) (b :: rev) []) := by
  rw [List.replicate_succ]
  mark_step

private theorem guess_end (b : Bool) (rev : Word) :
    step O b (config (some .guess) none [] rev []) = some (config (some .restore) none [] rev []) := by
  mark_step

private theorem restore_bit (b x : Bool) (rev query : Word) :
    step O b (config (some .restore) none [] (x :: rev) query) =
      some (config (some .restore) none [] rev (x :: query)) := by mark_step

private theorem restore_end (b : Bool) (query : Word) :
    step O b (config (some .restore) none [] [] query) = some (config (some .ask) none [] [] query) := by mark_step

private theorem ask (b : Bool) (query : Word) :
    step O b (config (some .ask) none [] [] query) = some (terminal O query) := rfl

private theorem halted (b : Bool) (c : Cfg) (stop : c.l = none) : step O b c = none := by
  obtain ⟨l, _, _⟩ := c
  cases stop
  rfl

private theorem restore_run (rev dest : Word) :
    UniformRun (step O) (config (some .restore) none [] rev dest) (rev.length + 2) (terminal O (rev.reverse ++ dest)) := by
  induction rev generalizing dest with
  | nil => exact .step (fun b => restore_end O b dest) (.step (fun b => ask O b dest) (.refl _))
  | cons x rev ih =>
    have run := UniformRun.step (fun b => restore_bit O b x rev dest) (ih (x :: dest))
    have time : rev.length + 2 + 1 = (x :: rev).length + 2 := by simp
    simpa only [time, List.reverse_cons, List.append_assoc, List.singleton_append] using run

private theorem guess_run (bits rev : Word) :
    Run (step O) (config (some .guess) none (List.replicate bits.length true) rev []) (bits.length + 1)
      (config (some .restore) none [] (bits.reverse ++ rev) []) := by
  induction bits generalizing rev with
  | nil => exact .step false (guess_end O false rev) (.refl _)
  | cons x bits ih =>
    have run := Run.step x (guess_bit O x bits.length rev) (ih (x :: rev))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] using run

theorem run_with_mark (addressPrefix mark : Word) :
    Run (step O) (start addressPrefix mark.length) (clock addressPrefix mark.length) (terminal O (addressPrefix ++ mark)) := by
  have guess := guess_run O mark addressPrefix.reverse
  have restore := (restore_run O (mark.reverse ++ addressPrefix.reverse) []).to_run false
  simp only [List.reverse_append, List.reverse_reverse, List.append_nil, List.length_append, List.length_reverse] at restore
  have run := ClockedTM2Budget.Machine.append_run guess restore
  simpa only [clock, start, show mark.length + 1 + (mark.length + addressPrefix.length + 2) =
    addressPrefix.length + 2 * mark.length + 3 by omega] using run

private theorem actual_finish (n : Nat) (rev : Word) {c : Cfg} {ticks : Nat}
    (run : Run (step O) (config (some .guess) none (List.replicate n true) rev []) ticks c) (stop : c.l = none) :
    ∃ mark : Word, mark.length = n ∧ c = terminal O (rev.reverse ++ mark) := by
  induction n generalizing rev c ticks with
  | zero =>
    cases run with
    | refl => cases stop
    | step b move next =>
      have same := Option.some.inj (move.symm.trans (guess_end O b rev))
      subst same
      obtain ⟨_, _, tail⟩ := (restore_run O rev []).drop_prefix next (fun b => halted O b c stop)
      cases tail with
      | refl => exact ⟨[], rfl, by simp⟩
      | step b move _ => rw [halted O b _ rfl] at move; cases move
  | succ n ih =>
    cases run with
    | refl => cases stop
    | step b move next =>
      have same := Option.some.inj (move.symm.trans (guess_bit O b n rev))
      subst same
      obtain ⟨mark, len, found⟩ := ih (b :: rev) next stop
      exact ⟨b :: mark, by simp [len], by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using found⟩

/-- Every accepted finite stack execution makes one literal query formed
from the addressPrefix and an arbitrary mark of the prescribed length. -/
theorem acceptance_exact (addressPrefix : Word) (n : Nat) :
    (∃ c ticks, Run (step O) (start addressPrefix n) ticks c ∧ ticks ≤ clock addressPrefix n ∧
        c.l = none ∧ c.var = some true) ↔
      ∃ mark : Word, mark.length = n ∧ O (addressPrefix ++ mark) = true := by
  constructor
  · rintro ⟨c, _, run, _, stop, yes⟩
    obtain ⟨mark, len, eq⟩ := actual_finish O n addressPrefix.reverse run stop
    have result : O (addressPrefix ++ mark) = true := by simpa [eq, terminal, config] using yes
    exact ⟨mark, len, result⟩
  · rintro ⟨mark, rfl, yes⟩
    exact ⟨terminal O (addressPrefix ++ mark), clock addressPrefix mark.length, run_with_mark O addressPrefix mark, le_rfl,
      rfl, congrArg some yes⟩

/-- When the layer tag and threshold predecessor have been prepared, the
finite stack verifier uses a linear branch clock and asks the literal
base oracle for the selected mark. -/
theorem prepared_threshold (q cut : Nat) (positive : 0 < cut) (fits : cut < 2 ^ q) :
    (∃ c ticks, Run (step O) (start (ClockedLayerThreshold.markAddress q cut []) (4 * q)) ticks c ∧
      ticks ≤ 10 * q + 4 ∧ c.l = none ∧ c.var = some true) ↔ layerThreshold q cut O = true := by
  classical
  let p := ClockedLayerThreshold.markAddress q cut []
  have cap : clock p (4 * q) = 10 * q + 4 := by
    simp only [p, clock, ClockedLayerThreshold.markAddress, List.length_append, List.length_replicate,
      List.length_cons, List.length_ofFn, List.length_nil, Nat.add_zero]
    omega
  have append (m : Word) : p ++ m = ClockedLayerThreshold.markAddress q cut m := by
    simp [p, ClockedLayerThreshold.markAddress, List.append_assoc]
  have semantics : (ClockedLayerThreshold.query q cut).truth O ↔
      ∃ m : Word, m.length = 4 * q ∧ O (p ++ m) = true := by
    rw [ClockedLayerThreshold.query, ClockedVerifier.query_truth]
    simpa only [ClockedLayerThreshold.initial, Nat.ne_of_gt positive, fits, ite_false, ite_true,
      List.nil_append, append] using ClockedLayerThreshold.accepts_marks q cut O (4 * q) [] (by simp)
  rw [← cap, acceptance_exact, ← ClockedLayerThreshold.query_answer q cut O]
  change _ ↔ @decide ((ClockedLayerThreshold.query q cut).truth O) (Classical.propDecidable _) = true
  rw [decide_eq_true_eq]
  exact semantics.symm

/-- Even without assuming a time bound, every accepting branch produces
a mark of the specified width that really belongs to the base oracle. -/
theorem acceptance_sound (addressPrefix : Word) (n : Nat) {c : Cfg} {ticks : Nat}
    (run : Run (step O) (start addressPrefix n) ticks c) (stop : c.l = none) (yes : c.var = some true) :
    ∃ mark : Word, mark.length = n ∧ O (addressPrefix ++ mark) = true := by
  obtain ⟨mark, len, eq⟩ := actual_finish O n addressPrefix.reverse run stop
  exact ⟨mark, len, by simpa [eq, terminal, config] using yes⟩

end NPOracle.OracleDiagonal.ClockedLayerMarkTM
