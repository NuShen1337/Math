import Theoretical.Machines.Core.FixedBlockSelectTMModel

namespace NPOracle.FixedBlockSelectTM

open Turing StateTransition

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "select_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, ready, config,
      jump, marker, bit, reject, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem skip_choice (s : Tapes) :
    machine.step (ready .choose { s with index := () :: s.index }) = some (ready .skip s) := by select_step

private theorem take_choice (s : Tapes) :
    machine.step (ready .choose { s with index := [] }) = some (ready .take { s with index := [] }) := by select_step

private theorem skip_bit (b : Bool) (s : Tapes) :
    machine.step (ready .skip { s with source := b :: s.source, width := () :: s.width }) =
      some (ready .skip { s with skipped := () :: s.skipped }) := by cases b <;> select_step

private theorem skip_end (s : Tapes) :
    machine.step (ready .skip { s with width := [] }) = some (ready .reset { s with width := [] }) := by select_step

private theorem skip_row (row : List Bool) (s : Tapes) (saved : Nat) :
    RunsIn (ready .skip { s with
      source := row ++ s.source
      width := List.replicate row.length ()
      skipped := List.replicate saved () })
      (ready .reset { s with width := [], skipped := List.replicate (row.length + saved) () }) (row.length + 1) := by
  induction row generalizing saved with
  | nil =>
    simpa only [List.nil_append, List.length_nil, List.replicate_zero, Nat.zero_add] using
      (one (skip_end { s with skipped := List.replicate saved () }))
  | cons b row ih =>
    have first := one (skip_bit b { s with
      source := row ++ s.source
      width := List.replicate row.length ()
      skipped := List.replicate saved () })
    have count : row.length + (saved + 1) = row.length + 1 + saved := by omega
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, count, Nat.add_comm 1 (row.length + 1)] using
      follow first (ih (saved + 1))

private theorem reset_bit (s : Tapes) :
    machine.step (ready .reset { s with skipped := () :: s.skipped }) =
      some (ready .reset { s with width := () :: s.width }) := by select_step

private theorem reset_end (s : Tapes) :
    machine.step (ready .reset { s with skipped := [] }) = some (ready .choose { s with skipped := [] }) := by select_step

private theorem reset_count (n : Nat) (s : Tapes) (already : Nat) :
    RunsIn (ready .reset { s with width := List.replicate already (), skipped := List.replicate n () })
      (ready .choose { s with width := List.replicate (n + already) (), skipped := [] }) (n + 1) := by
  induction n generalizing already with
  | zero => simpa only [Nat.zero_add, List.replicate_zero] using one (reset_end { s with width := List.replicate already () })
  | succ n ih =>
    have first := one (reset_bit { s with skipped := List.replicate n (), width := List.replicate already () })
    simpa only [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 already, Nat.add_comm 1 (n + 1)] using
      follow first (ih (already + 1))

private theorem take_bit (b : Bool) (s : Tapes) :
    machine.step (ready .take { s with source := b :: s.source, width := () :: s.width }) =
      some (ready .take { s with backward := b :: s.backward }) := by cases b <;> select_step

private theorem take_end (s : Tapes) :
    machine.step (ready .take { s with width := [] }) = some (ready .restore { s with width := [] }) := by select_step

private theorem take_row (row : List Bool) (s : Tapes) :
    RunsIn (ready .take { s with source := row ++ s.source, width := List.replicate row.length () })
      (ready .restore { s with width := [], backward := row.reverse ++ s.backward }) (row.length + 1) := by
  induction row generalizing s with
  | nil => exact one (take_end s)
  | cons b row ih =>
    have first := one (take_bit b { s with source := row ++ s.source, width := List.replicate row.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1 (row.length + 1)] using
      follow first (ih { s with backward := b :: s.backward })

private theorem restore_bit (b : Bool) (s : Tapes) :
    machine.step (ready .restore { s with backward := b :: s.backward }) =
      some (ready .restore { s with output := b :: s.output }) := by cases b <;> select_step

private theorem restore_end (s : Tapes) :
    machine.step (ready .restore { s with backward := [] }) =
      some (config none { found := true } { s with backward := [] }) := by select_step

private theorem restore_row (rev : List Bool) (s : Tapes) :
    RunsIn (ready .restore { s with backward := rev })
      (config none { found := true } { s with backward := [], output := rev.reverse ++ s.output }) (rev.length + 1) := by
  induction rev generalizing s with
  | nil => exact one (restore_end s)
  | cons b rev ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      Nat.add_comm 1 (rev.length + 1)] using
      follow (one (restore_bit b { s with backward := rev })) (ih { s with output := b :: s.output })

private theorem skip_to_next (row suffix : List Bool) (index : Nat) :
    RunsIn (start (row ++ suffix) row.length (index + 1))
      (start suffix row.length index) (2 * row.length + 3) := by
  let s : Tapes := { source := suffix, index := List.replicate index () }
  have choice := one (skip_choice { s with source := row ++ suffix, width := List.replicate row.length () })
  have consume := skip_row row s 0
  have reset := reset_count row.length s 0
  have clock : 1 + (row.length + 1) + (row.length + 1) = 2 * row.length + 3 := by omega
  simpa only [s, start, List.replicate_succ, Nat.add_zero, List.replicate_zero, clock] using
    follow (follow choice consume) reset

private theorem take_first (row suffix : List Bool) :
    RunsIn (start (row ++ suffix) row.length 0) (finish row suffix) (2 * row.length + 3) := by
  let s : Tapes := { source := suffix }
  have choose := one (take_choice { s with source := row ++ suffix, width := List.replicate row.length () })
  have take := take_row row s
  have restore := restore_row row.reverse s
  have clock : 1 + (row.length + 1) + (row.length + 1) = 2 * row.length + 3 := by omega
  simp only [s, List.append_nil, List.reverse_reverse, List.length_reverse] at take restore
  simpa only [s, start, finish, List.replicate_zero, clock] using follow (follow choose take) restore

/-- Select a fixed-width row from its flat representation. The machine
consumes the preceding rows and leaves the suffix immediately after the selected row. -/
theorem run_select (width : Nat) (previous : List (List Bool)) (row suffix : List Bool)
    (fixed : ∀ p ∈ previous, p.length = width) (size : row.length = width) :
    RunsIn (start (previous.flatten ++ row ++ suffix) width previous.length)
      (finish row suffix) (timeBound width previous.length) := by
  induction previous with
  | nil => simpa only [List.flatten_nil, List.nil_append, List.length_nil, timeBound, Nat.zero_add, Nat.one_mul, size]
      using take_first row suffix
  | cons p previous ih =>
    have psize := fixed p List.mem_cons_self
    have first := skip_to_next p (previous.flatten ++ row ++ suffix) previous.length
    rw [psize] at first
    have next := ih (fun q hq => fixed q (List.mem_cons_of_mem _ hq))
    simpa only [List.flatten_cons, List.append_assoc, List.length_cons, timeBound, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (2 * width + 3)] using follow first next

end NPOracle.FixedBlockSelectTM
