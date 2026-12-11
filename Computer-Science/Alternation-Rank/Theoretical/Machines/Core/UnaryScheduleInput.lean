import Theoretical.Machines.Core.UnaryScheduleTMModel

namespace NPOracle.UnaryScheduleTM

open Turing StateTransition Polynomial

noncomputable section

variable {n : Nat} (P : Fin n → Polynomial Nat)

abbrev RunsIn (a b : Cfg P) (m : Nat) := Nonempty (EvalsToInTime (machine P).step a (some b) m)

theorem one {a b : Cfg P} (h : (machine P).step a = some b) : RunsIn P a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow {a b c : Cfg P} {m k : Nat} (h : RunsIn P a b m) (g : RunsIn P b c k) :
    RunsIn P a c (m + k) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine P).step m k _ _ _ h g⟩

private def readState (restore : Bool) (word rev : List Bool) (width : Nat) : Cfg P :=
  ⟨some (.inl restore),none,bank word rev width false 0 (fun _ => 0)⟩

local macro "read_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, jump, readState,
      bank, UnaryProductTM.cells, List.replicate_succ, Function.update] <;> congr 2 <;>
      funext k <;> rcases k with (b | ((b|b) | i)) <;> first | rfl | cases b <;> rfl)

private theorem read_word (word rev : List Bool) (m : Nat) :
    RunsIn P (readState P false word rev m) (readState P true [] (word.reverse ++ rev) (m + word.length))
      (word.length + 1) := by
  induction word generalizing rev m with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.add_zero]
    apply one
    read_step
  | cons b tail ih =>
    have step : (machine P).step (readState P false (b::tail) rev m) =
        some (readState P false tail (b::rev) (m+1)) := by read_step
    have h := follow P (one P step) (ih (b::rev) (m+1))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [show m + (tail.length + 1) = m + 1 + tail.length by omega, Nat.add_comm (tail.length+1) 1]
    exact h

private def ready (word : List Bool) (width : Nat) : Cfg P :=
  ⟨some (.inr (.inl 0)),none,bank word [] width false 0 (fun _ => 0)⟩

private theorem restore_word (rev word : List Bool) (m : Nat) :
    RunsIn P (readState P true word rev m) (ready P (rev.reverse ++ word) m) (rev.length + 1) := by
  induction rev generalizing word with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    apply one
    unfold ready
    read_step
  | cons b tail ih =>
    have step : (machine P).step (readState P true word (b::tail) m) =
        some (readState P true (b::word) tail m) := by read_step
    have h := follow P (one P step) (ih (b::word))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [Nat.add_comm (tail.length+1) 1]
    exact h

theorem run_input (word : List Bool) :
    RunsIn P (initList (machine P) word) (stage P word 0) ((work P 0).eval word.length) := by
  have first : initList (machine P) word = readState P false word [] 0 := by
    simp only [machine, initList, readState]
    congr 1
    funext k
    rcases k with (b | ((b|b) | i)) <;> first | rfl | cases b <;> rfl
  have zero : counts P word.length 0 = fun _ => 0 := by funext i; simp [counts]
  have load := read_word P word [] 0
  rw [List.append_nil,Nat.zero_add] at load
  have h := follow P load (restore_word P word.reverse [] word.length)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  rw [first, work, eval_mul, eval_C, eval_add, eval_X, eval_C, two_mul]
  unfold stage
  rw [Fin.val_zero, zero]
  exact h

end

end NPOracle.UnaryScheduleTM
