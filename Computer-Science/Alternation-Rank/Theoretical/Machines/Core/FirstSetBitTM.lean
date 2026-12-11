import Theoretical.Machines.Core.FirstSetBitTMModel

namespace NPOracle.FirstSetBitTM

open Turing StateTransition

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (bound : m ≤ n) : RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans bound⟩⟩

local macro "mask_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, Function.update,
      List.replicate_succ] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem scan_false (mask : List Bool) (n : Nat) :
    machine.step (config (some .scan) none (false :: mask) n) = some (config (some .scan) none mask (n + 1)) := by mask_step

private theorem scan_true (mask : List Bool) (n : Nat) :
    machine.step (config (some .scan) none (true :: mask) n) = some (config none (some true) mask n) := by mask_step

private theorem scan_end (n : Nat) :
    machine.step (config (some .scan) none [] n) = some (config (some .clear) none [] n) := by mask_step

private theorem clear_bit (n : Nat) :
    machine.step (config (some .clear) none [] (n + 1)) = some (config (some .clear) none [] n) := by mask_step

private theorem clear_end : machine.step (config (some .clear) none [] 0) = some (config none none [] 0) := by mask_step

private theorem clear_run (n : Nat) : RunsIn (config (some .clear) none [] n) (config none none [] 0) (n + 1) := by
  induction n with
  | zero => exact one clear_end
  | succ n ih => simpa only [Nat.add_comm 1 (n + 1)] using follow (one (clear_bit n)) ih

private theorem scan_run (mask : List Bool) (skipped : Nat) :
    RunsIn (config (some .scan) none mask skipped)
      (match mask.findIdx? id with
      | none => config none none [] 0
      | some j => config none (some true) (mask.drop (j + 1)) (skipped + j))
      (skipped + timeBound mask.length) := by
  induction mask generalizing skipped with
  | nil =>
    simp only [List.findIdx?_nil, List.length_nil, timeBound]
    exact widen (follow (one (scan_end skipped)) (clear_run skipped)) (by omega)
  | cons b mask ih =>
    cases b with
    | true =>
      simp only [List.findIdx?_cons, id_eq, List.drop_succ_cons]
      exact widen (one (scan_true mask skipped)) (by unfold timeBound; omega)
    | false =>
      have rest := ih (skipped + 1)
      have full := follow (one (scan_false mask skipped)) rest
      cases found : mask.findIdx? id with
      | none =>
        simp only [found, List.findIdx?_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Option.map_none] at full ⊢
        exact widen full (by simp only [timeBound, List.length_cons]; omega)
      | some j =>
        simp only [found, List.findIdx?_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          List.drop_succ_cons] at full ⊢
        have count : skipped + 1 + j = skipped + (j + 1) := by omega
        rw [count] at full
        exact widen full (by simp only [timeBound, List.length_cons]; omega)

/-- Decode the first set bit as a unary index. For an all-zero mask the
index tape is cleared and the finite register reports that no bit was set. -/
theorem run_mask (mask : List Bool) : RunsIn (start mask) (final mask) (timeBound mask.length) := by
  have run := scan_run mask 0
  cases h : mask.findIdx? id <;> simpa only [start, final, h, Nat.zero_add] using run

end NPOracle.FirstSetBitTM
