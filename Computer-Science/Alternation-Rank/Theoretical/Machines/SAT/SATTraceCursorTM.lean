import Theoretical.Machines.SAT.SATTraceCursorTMModel

namespace NPOracle.SATTraceCursorTM

open Turing StateTransition

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "cursor_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, next, readBit,
      Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem claim_step (claim : Bool) (t : Tapes) :
    machine.step (config (some .claim) none { t with trace := claim :: t.trace }) =
      some (config (some .copyHistory) (some claim) t) := by cursor_step

private theorem copy_bit (b claim : Bool) (t : Tapes) :
    machine.step (config (some .copyHistory) (some claim) { t with before := b :: t.before }) =
      some (config (some .copyHistory) (some claim) { t with history := b :: t.history, backup := b :: t.backup }) := by cursor_step

private theorem copy_end (claim : Bool) (t : Tapes) :
    machine.step (config (some .copyHistory) (some claim) { t with before := [] }) =
      some (config (some .restoreBefore) (some claim) { t with before := [] }) := by cursor_step

private theorem copy_history (bits : List Bool) (claim : Bool) (t : Tapes) :
    RunsIn (config (some .copyHistory) (some claim) { t with before := bits })
      (config (some .restoreBefore) (some claim) { t with
        before := []
        history := bits.reverse ++ t.history
        backup := bits.reverse ++ t.backup }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (copy_end claim t)
  | cons b bits ih =>
    have first := one (copy_bit b claim { t with before := bits })
    have rest := ih { t with history := b :: t.history, backup := b :: t.backup }
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first rest

private theorem restore_before_bit (b claim : Bool) (t : Tapes) :
    machine.step (config (some .restoreBefore) (some claim) { t with backup := b :: t.backup }) =
      some (config (some .restoreBefore) (some claim) { t with before := b :: t.before }) := by cursor_step

private theorem restore_before_end (claim : Bool) (t : Tapes) :
    machine.step (config (some .restoreBefore) (some claim) { t with backup := [] }) =
      some (config (some .take) (some claim) { t with backup := [], before := claim :: t.before }) := by cursor_step

private theorem restore_before (bits : List Bool) (claim : Bool) (t : Tapes) :
    RunsIn (config (some .restoreBefore) (some claim) { t with backup := bits })
      (config (some .take) (some claim) { t with backup := [], before := claim :: (bits.reverse ++ t.before) }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restore_before_end claim t)
  | cons b bits ih =>
    have first := one (restore_before_bit b claim { t with backup := bits })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with before := b :: t.before })

private theorem take_bit (b claim : Bool) (t : Tapes) :
    machine.step (config (some .take) (some claim) { t with witnesses := b :: t.witnesses, width := () :: t.width }) =
      some (config (some .take) (some claim) { t with backward := b :: t.backward, used := () :: t.used }) := by cursor_step

private theorem take_end (claim : Bool) (t : Tapes) :
    machine.step (config (some .take) (some claim) { t with width := [] }) =
      some (config (some .restoreCandidate) (some claim) { t with width := [] }) := by cursor_step

private theorem take_candidate (bits : List Bool) (claim : Bool) (t : Tapes) (used : Nat) :
    RunsIn (config (some .take) (some claim) { t with
      witnesses := bits ++ t.witnesses
      width := List.replicate bits.length ()
      used := List.replicate used () })
      (config (some .restoreCandidate) (some claim) { t with
        width := []
        backward := bits.reverse ++ t.backward
        used := List.replicate (bits.length + used) () }) (bits.length + 1) := by
  induction bits generalizing t used with
  | nil =>
    simpa only [List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add, List.replicate_zero] using
      (one (take_end claim { t with used := List.replicate used () }))
  | cons b bits ih =>
    have first := one (take_bit b claim { t with
      witnesses := bits ++ t.witnesses
      width := List.replicate bits.length ()
      used := List.replicate used () })
    have rest := ih { t with backward := b :: t.backward } (used + 1)
    have count : bits.length + (used + 1) = (bits.length + 1) + used := by omega
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, count, Nat.add_comm 1 (bits.length + 1)] using follow first rest

private theorem candidate_bit (b claim : Bool) (t : Tapes) :
    machine.step (config (some .restoreCandidate) (some claim) { t with backward := b :: t.backward, used := () :: t.used }) =
      some (config (some .restoreCandidate) (some claim) { t with width := () :: t.width, candidate := b :: t.candidate }) := by cursor_step

private theorem candidate_end (claim : Bool) (t : Tapes) :
    machine.step (config (some .restoreCandidate) (some claim) { t with backward := [] }) =
      some (config none (some claim) { t with backward := [] }) := by cursor_step

private theorem restore_candidate (bits : List Bool) (claim : Bool) (t : Tapes) (width : Nat) :
    RunsIn (config (some .restoreCandidate) (some claim) { t with
      backward := bits
      used := List.replicate bits.length ()
      width := List.replicate width () })
      (config none (some claim) { t with
        backward := []
        used := []
        width := List.replicate (bits.length + width) ()
        candidate := bits.reverse ++ t.candidate }) (bits.length + 1) := by
  induction bits generalizing t width with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, List.replicate_zero, Nat.zero_add] using
      (one (candidate_end claim { t with used := [], width := List.replicate width () }))
  | cons b bits ih =>
    have first := one (candidate_bit b claim { t with
      backward := bits
      used := List.replicate bits.length ()
      width := List.replicate width () })
    have rest := ih { t with candidate := b :: t.candidate } (width + 1)
    have count : bits.length + (width + 1) = (bits.length + 1) + width := by omega
    simpa only [List.replicate_succ, List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, count, Nat.add_comm 1 (bits.length + 1)] using follow first rest

/-- Advance to the next claimed answer. Return its preceding history
and exactly one witness block, while updating the reversed history and
keeping the unread trace and witness suffixes on their input stacks. -/
theorem run_next (claim : Bool) (traceTail witnessTail before bits : List Bool) :
    RunsIn (start (claim :: traceTail) (bits ++ witnessTail) before bits.length)
      (final claim traceTail witnessTail before bits) (timeBound before.length bits.length) := by
  let base : Tapes := { trace := traceTail, witnesses := bits ++ witnessTail, width := List.replicate bits.length () }
  have read := one (claim_step claim { base with before := before.reverse })
  have copy := copy_history before.reverse claim base
  have restore := restore_before before claim { base with history := before }
  let advancing : Tapes := { trace := traceTail, witnesses := witnessTail, before := claim :: before.reverse, history := before }
  have take := take_candidate bits claim advancing 0
  have selected := restore_candidate bits.reverse claim advancing 0
  simp only [base, advancing, List.reverse_reverse, List.length_reverse, List.append_nil, Nat.add_zero, List.replicate_zero] at copy restore take selected
  have run := follow (follow (follow (follow read copy) restore) take) selected
  have time : 1 + (before.length + 1) + (before.length + 1) + (bits.length + 1) + (bits.length + 1) =
      timeBound before.length bits.length := by unfold timeBound; omega
  simpa only [base, start, final, time] using run

end NPOracle.SATTraceCursorTM
