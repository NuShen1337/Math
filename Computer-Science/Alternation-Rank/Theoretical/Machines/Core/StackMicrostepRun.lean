import Theoretical.Machines.Core.StackMicrostepRunModel
import Theoretical.Machines.Core.StackMicrostep

namespace NPOracle.StackMicrostep

open Turing NondeterministicTime

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]

private theorem append_run {Config A : Type} {step : A → Config → Option Config}
    {a b c : Config} {m n : Nat} (first : Run step a m b) (last : Run step b n c) :
    Run step a (m + n) c := by
  induction first with
  | refl a => simpa only [Nat.zero_add] using last
  | @step a b c m choice move rest ih =>
    simpa only [Nat.add_right_comm m 1 n] using Run.step choice move (ih last)

private theorem compile_instruction (program : Program Γ Λ σ Choice) (choice : Choice)
    {a b : TM2.Cfg Γ Λ σ} (step : TM2.step (program choice) a = some b)
    (bound : Nat) (clock : ∀ l, statementClock (program choice l) + 1 ≤ bound) :
    ∃ t ≤ bound, Run (transition program) (State.ofTM2 a) t (State.ofTM2 b) := by
  obtain ⟨label, reg, tapes⟩ := a
  cases label with
  | none => cases step
  | some l =>
    change some (TM2.stepAux (program choice l) reg tapes) = some b at step
    cases step
    obtain ⟨t, le, actual⟩ := run_one_instruction program choice l reg tapes
    exact ⟨t, le.trans (clock l), actual⟩

theorem compile_run [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice)
    {a b : TM2.Cfg Γ Λ σ} {ticks : Nat} (run : Run (fun c => TM2.step (program c)) a ticks b) :
    ∃ time ≤ ticks * instructionClock program,
      Run (transition program) (State.ofTM2 a) time (State.ofTM2 b) := by
  induction run with
  | refl a => exact ⟨0, Nat.zero_le _, .refl _⟩
  | @step a b c ticks choice move rest ih =>
    have clock (l : Λ) : statementClock (program choice l) + 1 ≤ instructionClock program :=
      Finset.le_sup (f := fun v : Choice × Λ => statementClock (program v.1 v.2) + 1) (Finset.mem_univ (choice, l))
    obtain ⟨m, hm, segment⟩ := compile_instruction program choice move _ clock
    obtain ⟨n, hn, remaining⟩ := ih
    refine ⟨m + n, ?_, append_run segment remaining⟩
    simpa only [Nat.succ_mul, Nat.add_comm (instructionClock program)] using Nat.add_le_add hm hn

theorem halted_stutter (program : Program Γ Λ σ Choice) (s : TM2.Cfg Γ Λ σ) (halted : s.l = none) :
    transition program none (State.ofTM2 s) = some (State.ofTM2 s) := by
  obtain ⟨l, r, tapes⟩ := s
  cases halted
  rfl

theorem compile_run_to_clock [Fintype Λ] [Fintype Choice] (program : Program Γ Λ σ Choice)
    {a b : TM2.Cfg Γ Λ σ} {ticks time : Nat} (halted : b.l = none)
    (run : Run (fun c => TM2.step (program c)) a ticks b)
    (bound : ticks * instructionClock program ≤ time) :
    Run (transition program) (State.ofTM2 a) time (State.ofTM2 b) := by
  obtain ⟨m, hm, actual⟩ := compile_run program run
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hm.trans bound)
  clear bound
  have padding : Run (transition program) (State.ofTM2 b) k (State.ofTM2 b) := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact .step none (halted_stutter program b halted) ih
  exact append_run actual padding

end NPOracle.StackMicrostep
