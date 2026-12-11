import Theoretical.Machines.BitOracle.BitSkipModel
import Theoretical.Machines.BitOracle.BitEmit

namespace NPOracle.BitSkip

open Turing StateTransition Polynomial ThresholdEncoding

private def state (q : Option Bool) (w : List Bool) (n : Nat) : Cfg :=
  ⟨q, none, fun k => if k then List.replicate n true else w⟩

private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem step {a b c : Cfg} {m n : Nat} (h : machine.step a = some b) (k : Runs b c m)
    (le : m + 1 ≤ n) : Runs a c n := by
  obtain ⟨k⟩ := k
  have run := EvalsToInTime.trans machine.step 1 m _ _ _ ⟨⟨1,h⟩,le_rfl⟩ k
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans le⟩⟩

local macro "next_cfg" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, clear, state,
      Function.update, List.replicate_succ] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem tail_drop (w : List Bool) : w.tail = w.drop 1 := by cases w <;> rfl

private theorem discard (n : Nat) (w : List Bool) :
    Runs (state (some true) w n) (state none (w.drop n) 0) (n+1) := by
  induction n generalizing w with
  | zero =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change machine.step (state (some true) w 0) = some (state none w 0)
    next_cfg
  | succ n ih =>
    have h : machine.step (state (some true) w (n+1)) = some (state (some true) w.tail n) := by
      next_cfg
    have run := ih w.tail
    rw [tail_drop, List.drop_drop, Nat.add_comm 1] at run
    rw [tail_drop] at h
    exact step h run le_rfl

private theorem scan (w : List Bool) (n : Nat) :
    Runs (state (some false) w n) (state none ((skip w).drop n) 0) (2*w.length+n+2) := by
  induction w generalizing n with
  | nil =>
    have h : machine.step (state (some false) [] n) = some (state (some true) [] n) := by next_cfg
    exact step h (discard n []) (by omega)
  | cons b w ih =>
    rw [List.length_cons]
    cases b with
    | false =>
      have h : machine.step (state (some false) (false :: w) n) = some (state (some true) w n) := by next_cfg
      exact step h (discard n w) (by omega)
    | true =>
      have h : machine.step (state (some false) (true :: w) n) = some (state (some false) w (n+1)) := by next_cfg
      rw [skip, tail_drop, List.drop_drop, Nat.add_comm 1 n]
      exact step h (ih _) (by omega)

theorem run (w : List Bool) :
    Nonempty (TM2OutputsInTime machine w (some (skip w)) (clock.eval w.length)) := by
  have init : initList machine w = state (some false) w 0 := by
    refine congrArg (TM2.Cfg.mk _ none) ?_
    funext k
    cases k <;> rfl
  have stop : haltList machine (skip w) = state none (skip w) 0 := by
    refine congrArg (TM2.Cfg.mk _ none) ?_
    funext k
    cases k <;> rfl
  change Runs (initList machine w) (haltList machine (skip w)) _
  rw [init, stop, clock, eval_add, eval_mul, eval_X, eval_ofNat]
  exact scan w 0

theorem skip_unary (i : Nat) (w : List Bool) : skip (unary i ++ w) = w.drop i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (skip (unary i ++ w)).tail = _
    rw [ih, tail_drop, List.drop_drop]

theorem computes : BitEmit.Computes skip :=
  ⟨⟨machine,rfl,rfl,skip,clock,run⟩,rfl⟩

end NPOracle.BitSkip
