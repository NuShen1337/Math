import Theoretical.Machines.SAT.SATSelectBundleTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelect

namespace NPOracle.SATSelectBundleTM

open Turing StateTransition AdaptiveSATBlocks

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩
theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (bound : m ≤ n) : RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans bound⟩⟩

def chosen (mask random : List Bool) (t : Tables) (n : Nat) : Cfg :=
  ⟨some (.inr (.inl (.shift,.choose))), .inr (.inl {}), bank mask random (initial t n)⟩

variable (random : List Bool) (t : Tables)

local macro "mask_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, enter, jump, looking, chosen,
      bank, initial, FixedBlockSelectTM.start, FixedBlockSelectTM.ready, FixedBlockSelectTM.config,
      List.replicate_succ, Function.update] <;> congr 2 <;> funext k <;>
        rcases k with (⟨p,k⟩ | _ | u) <;> [cases p <;> cases k; skip; cases u] <;> rfl)

private theorem scan_false (mask : List Bool) (n : Nat) :
    machine.step (looking .scan (false :: mask) random t n) = some (looking .scan mask random t (n + 1)) := by mask_step

private theorem scan_true (mask : List Bool) (n : Nat) :
    machine.step (looking .scan (true :: mask) random t n) = some (chosen mask random t n) := by mask_step

private theorem scan_end (n : Nat) :
    machine.step (looking .scan [] random t n) = some (looking .clear [] random t n) := by mask_step

private theorem clear_bit (n : Nat) :
    machine.step (looking .clear [] random t (n + 1)) = some (looking .clear [] random t n) := by mask_step

private theorem clear_end : machine.step (looking .clear [] random t 0) = some (chosen [] random t 0) := by mask_step

private theorem clear_run (n : Nat) : RunsIn (looking .clear [] random t n) (chosen [] random t 0) (n + 1) := by
  induction n with
  | zero => exact one (clear_end random t)
  | succ n ih => simpa only [Nat.add_comm 1 (n + 1)] using follow (one (clear_bit random t n)) ih

private theorem scan_run (mask : List Bool) (skipped : Nat) :
    RunsIn (looking .scan mask random t skipped)
      (match mask.findIdx? id with
      | none => chosen [] random t 0
      | some j => chosen (mask.drop (j + 1)) random t (skipped + j))
      (skipped + FirstSetBitTM.timeBound mask.length) := by
  induction mask generalizing skipped with
  | nil =>
    simp only [List.findIdx?_nil, List.length_nil, FirstSetBitTM.timeBound]
    exact widen (follow (one (scan_end random t skipped)) (clear_run random t skipped)) (by omega)
  | cons b mask ih =>
    cases b with
    | true =>
      simp only [List.findIdx?_cons, id_eq, List.drop_succ_cons]
      exact widen (one (scan_true random t mask skipped)) (by unfold FirstSetBitTM.timeBound; omega)
    | false =>
      have rest := ih (skipped + 1)
      have full := follow (one (scan_false random t mask skipped)) rest
      cases found : mask.findIdx? id with
      | none =>
        simp only [found, List.findIdx?_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Option.map_none] at full ⊢
        exact widen full (by simp only [FirstSetBitTM.timeBound, List.length_cons]; omega)
      | some j =>
        simp only [found, List.findIdx?_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          List.drop_succ_cons] at full ⊢
        have count : skipped + 1 + j = skipped + (j + 1) := by omega
        rw [count] at full
        exact widen full (by simp only [FirstSetBitTM.timeBound, List.length_cons]; omega)

/-- The three selection counters are equal even for an empty set of choices. -/
theorem run_index {m : Nat} (choice : Transcript (m + 1)) :
    let j := (selected choice).getD ⟨0, Nat.zero_lt_succ m⟩
    ∃ rest, RunsIn (start (List.ofFn choice) random t) (chosen rest random t j.val)
      (FirstSetBitTM.timeBound (m + 1)) := by
  have h := scan_run random t (List.ofFn choice) 0
  rw [AdaptiveSATRowSelect.mask_index, List.length_ofFn, Nat.zero_add] at h
  cases e : selected choice with
  | none => rw [e] at h; exact ⟨[],h⟩
  | some j =>
    simp only [e, Option.map_some, Nat.zero_add] at h
    exact ⟨_,h⟩

end NPOracle.SATSelectBundleTM
