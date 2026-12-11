import Theoretical.Machines.Core.UnaryProductTMModel

namespace NPOracle.UnaryProductTM

open Turing StateTransition

private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step x (some y) n)

private theorem one {x y : Cfg} (h : machine.step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q _ _ _ a b⟩

local macro "product_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, config, instructions, jump, pop, TM2.step, TM2.stepAux,
    cells, List.replicate_succ] <;> apply congrArg some <;> congr 1 <;> funext k <;> cases k <;> rfl)

private theorem open_cycle (count base : Nat) (out : List Bool) :
    machine.step (config (some .next) (count + 1) base 0 out) = some (config (some .save) count base 0 out) := by
  product_step

private theorem stop (base : Nat) (out : List Bool) :
    machine.step (config (some .next) 0 base 0 out) = some (config none 0 base 0 out) := by
  product_step

private theorem save_step (count base scratch : Nat) (out : List Bool) :
    machine.step (config (some .save) count (base + 1) scratch out) =
      some (config (some .save) count base (scratch + 1) out) := by product_step

private theorem save_finish (count scratch : Nat) (out : List Bool) :
    machine.step (config (some .save) count 0 scratch out) =
      some (config (some .restore) count 0 scratch out) := by product_step

private theorem restore_step (count base scratch : Nat) (out : List Bool) :
    machine.step (config (some .restore) count base (scratch + 1) out) =
      some (config (some .restore) count (base + 1) scratch (true :: out)) := by product_step

private theorem restore_finish (count base : Nat) (out : List Bool) :
    machine.step (config (some .restore) count base 0 out) =
      some (config (some .next) count base 0 out) := by product_step

private theorem save_run (count base scratch : Nat) (out : List Bool) :
    RunsIn (config (some .save) count base scratch out)
      (config (some .restore) count 0 (base + scratch) out) (base + 1) := by
  induction base generalizing scratch with
  | zero => simpa only [Nat.zero_add] using one (save_finish count scratch out)
  | succ base ih =>
    have h := follow (one (save_step count base scratch out)) (ih (scratch + 1))
    have sum : base + (scratch + 1) = base + 1 + scratch := by omega
    rw [sum, Nat.add_comm 1 (base + 1)] at h
    exact h

private theorem restore_run (count base scratch : Nat) (out : List Bool) :
    RunsIn (config (some .restore) count base scratch out)
      (config (some .next) count (scratch + base) 0 (cells scratch ++ out)) (scratch + 1) := by
  induction scratch generalizing base out with
  | zero => simpa only [Nat.zero_add, cells, List.replicate_zero, List.nil_append] using one (restore_finish count base out)
  | succ scratch ih =>
    have h := follow (one (restore_step count base scratch out)) (ih (base + 1) (true :: out))
    have sum : scratch + (base + 1) = scratch + 1 + base := by omega
    have output : cells scratch ++ true :: out = cells (scratch + 1) ++ out := by
      unfold cells
      rw [List.replicate_add, List.append_assoc]
      rfl
    rw [sum, output, Nat.add_comm 1 (scratch + 1)] at h
    exact h

/-- Unary multiplication preserves the source length and an arbitrary
output suffix. The scratch stack and counter are empty at halt. -/
theorem run_product (count base : Nat) (out : List Bool) :
    RunsIn (config (some .next) count base 0 out)
      (config none 0 base 0 (cells (count * base) ++ out)) (count * (2 * base + 3) + 1) := by
  induction count generalizing out with
  | zero => simpa only [Nat.zero_mul, cells, List.replicate_zero, List.nil_append, Nat.zero_add] using one (stop base out)
  | succ count ih =>
    have a := follow (one (open_cycle count base out)) (save_run count base 0 out)
    rw [Nat.add_zero] at a
    have b := restore_run count 0 base out
    rw [Nat.add_zero] at b
    have run := follow (follow a b) (ih (cells base ++ out))
    have time : 1 + (base + 1) + (base + 1) + (count * (2 * base + 3) + 1) = (count + 1) * (2 * base + 3) + 1 := by ring
    have output : cells (count * base) ++ (cells base ++ out) = cells ((count + 1) * base) ++ out := by
      simp only [cells, Nat.add_mul, Nat.one_mul, List.replicate_add, List.append_assoc]
    rw [time, output] at run
    exact run

end NPOracle.UnaryProductTM
