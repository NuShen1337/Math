import Theoretical.Machines.Core.StackCopyTMModel

namespace NPOracle.StackCopyTM

open Turing StateTransition

variable {α : Type}

variable [Inhabited α]

private abbrev step : Cfg α → Option (Cfg α) := TM2.step instructions
private abbrev RunsIn (x y : Cfg α) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg α} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg α} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

local macro "copy_step" : tactic =>
  `(tactic| simp [step, config, instructions, jump, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k <;> rfl)

private theorem save_bit (b : α) (src scratch dst : List α) :
    step (config (some .save) (b :: src) scratch dst) = some (config (some .save) src (b :: scratch) dst) := by
  copy_step

private theorem save_last (scratch dst : List α) :
    step (config (some .save) [] scratch dst) = some (config (some .copy) [] scratch dst) := by copy_step

private theorem save_run (src scratch dst : List α) :
    RunsIn (config (some .save) src scratch dst) (config (some .copy) [] (src.reverse ++ scratch) dst) (src.length+1) := by
  induction src generalizing scratch with
  | nil => exact one (save_last scratch dst)
  | cons b src ih =>
    have h := thenRun (one (save_bit b src scratch dst)) (ih (b :: scratch))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (src.length+1)] using h

private theorem copy_bit (b : α) (src scratch dst : List α) :
    step (config (some .copy) src (b :: scratch) dst) = some (config (some .copy) (b :: src) scratch (b :: dst)) := by
  copy_step

private theorem copy_last (src dst : List α) :
    step (config (some .copy) src [] dst) = some (config none src [] dst) := by copy_step

private theorem copy_run (src scratch dst : List α) :
    RunsIn (config (some .copy) src scratch dst) (config none (scratch.reverse ++ src) [] (scratch.reverse ++ dst))
      (scratch.length+1) := by
  induction scratch generalizing src dst with
  | nil => exact one (copy_last src dst)
  | cons b scratch ih =>
    have h := thenRun (one (copy_bit b src scratch dst)) (ih (b :: src) (b :: dst))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (scratch.length+1)] using h

/-- Copy a tape without consuming it. The destination keeps its earlier
contents after the newly prepended word, and scratch is empty on exit. -/
theorem run_copy [Fintype α] (src dst : List α) :
    Nonempty (EvalsToInTime (machine (α := α)).step (start src dst) (some (final src dst)) (2*(src.length+1))) := by
  have a := save_run src [] dst
  have b := copy_run [] src.reverse dst
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at a b
  rw [two_mul]
  exact thenRun a b

end NPOracle.StackCopyTM
