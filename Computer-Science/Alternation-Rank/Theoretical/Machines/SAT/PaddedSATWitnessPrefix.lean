import Theoretical.Machines.SAT.PaddedSATWitnessTMModel
import Theoretical.Machines.SAT.SATWitnessPreparationTM
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.PaddedSATWitnessTM

open Turing StateTransition ThresholdEncoding

abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) time)

theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg} {m n : Nat} (first : RunsIn a b m) (next : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (bound : m ≤ n) : RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans bound⟩⟩

local macro "prefix_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, ready, tapes,
      storeBit, readBit, jump, reject, Function.update] <;>
    congr 2 <;> funext k <;> cases k with
    | inl l => cases l <;> rfl
    | inr k => cases k with | prepare l => cases l <;> rfl | evaluate _ => rfl)

private theorem width_true (w : Work) :
    machine.step (ready .width { w with word := true :: w.word }) =
      some (ready .width { w with markers := true :: w.markers, reversed := true :: w.reversed }) := by
  prefix_step

private theorem width_false (w : Work) :
    machine.step (ready .width { w with word := false :: w.word }) =
      some (ready .restoreQuery { w with reversed := false :: w.reversed }) := by prefix_step

private theorem width_run (n : Nat) (w : Work) :
    RunsIn (ready .width { w with word := unary n ++ w.word })
      (ready .restoreQuery { w with
        markers := List.replicate n true ++ w.markers
        reversed := (unary n).reverse ++ w.reversed }) (n + 1) := by
  induction n generalizing w with
  | zero => exact one (width_false w)
  | succ n ih =>
    have next := one (width_true { w with word := unary n ++ w.word })
    have rest := ih { w with markers := true :: w.markers, reversed := true :: w.reversed }
    have unaryStep : unary (n + 1) = true :: unary n := by simp [unary, List.replicate_succ]
    have markers : List.replicate n true ++ true :: w.markers = List.replicate (n + 1) true ++ w.markers := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      unaryStep, markers, Nat.add_comm 1 (n + 1)] using follow next rest

private theorem query_bit (b : Bool) (w : Work) :
    machine.step (ready .restoreQuery { w with reversed := b :: w.reversed }) =
      some (ready .restoreQuery { w with word := b :: w.word }) := by cases b <;> prefix_step

private theorem query_end (w : Work) :
    machine.step (ready .restoreQuery { w with reversed := [] }) =
      some (ready .takeWitness { w with reversed := [] }) := by prefix_step

private theorem restore_query (bits : List Bool) (w : Work) :
    RunsIn (ready .restoreQuery { w with reversed := bits })
      (ready .takeWitness { w with word := bits.reverse ++ w.word, reversed := [] }) (bits.length + 1) := by
  induction bits generalizing w with
  | nil => exact one (query_end w)
  | cons b bits ih =>
    have next := one (query_bit b { w with reversed := bits })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using follow next (ih { w with word := b :: w.word })

private theorem take_bit (b : Bool) (w : Work) :
    machine.step (ready .takeWitness { w with markers := true :: w.markers, padded := b :: w.padded }) =
      some (ready .takeWitness { w with reversed := b :: w.reversed }) := by cases b <;> prefix_step

private theorem take_end (w : Work) :
    machine.step (ready .takeWitness { w with markers := [] }) =
      some (ready .restoreWitness { w with markers := [] }) := by prefix_step

private theorem take_witness (front : List Bool) (w : Work) :
    RunsIn (ready .takeWitness { w with markers := List.replicate front.length true, padded := front ++ w.padded })
      (ready .restoreWitness { w with markers := [], reversed := front.reverse ++ w.reversed }) (front.length + 1) := by
  induction front generalizing w with
  | nil => exact one (take_end w)
  | cons b front ih =>
    have next := one (take_bit b { w with markers := List.replicate front.length true, padded := front ++ w.padded })
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append, Nat.add_comm 1 (front.length + 1)] using
      follow next (ih { w with reversed := b :: w.reversed })

private theorem restore_witness_bit (b : Bool) (w : Work) :
    machine.step (ready .restoreWitness { w with reversed := b :: w.reversed }) =
      some (ready .restoreWitness { w with candidate := b :: w.candidate }) := by cases b <;> prefix_step

private theorem restore_witness_end (w : Work) :
    machine.step (ready .restoreWitness { w with reversed := [] }) = some (ready .launch { w with reversed := [] }) := by
  prefix_step

private theorem restore_witness (bits : List Bool) (w : Work) :
    RunsIn (ready .restoreWitness { w with reversed := bits })
      (ready .launch { w with candidate := bits.reverse ++ w.candidate, reversed := [] }) (bits.length + 1) := by
  induction bits generalizing w with
  | nil => exact one (restore_witness_end w)
  | cons b bits ih =>
    have next := one (restore_witness_bit b { w with reversed := bits })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using follow next (ih { w with candidate := b :: w.candidate })

/-- Leave the raw SAT query intact. Move exactly its declared number of
witness bits onto the existing verifier's witness tape. -/
theorem run_prefix {word body : List Bool} {n : Nat} (arity : readUnary word = some (n, body))
    (padded : List Bool) (fits : n ≤ padded.length) :
    RunsIn (start word padded)
      (ready .launch { word := word, padded := padded.drop n, candidate := padded.take n }) (4 * n + 5) := by
  let front := padded.take n
  let tail := padded.drop n
  have length : front.length = n := by simp [front, Nat.min_eq_left fits]
  have split : front ++ tail = padded := List.take_append_drop _ _
  have first := width_run n { word := body, padded := padded }
  have query := restore_query (unary n).reverse { word := body, padded := padded, markers := List.replicate n true }
  have take := take_witness front { word := unary n ++ body, padded := tail }
  have restore := restore_witness front.reverse { word := unary n ++ body, padded := tail }
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, unary_length, length, split] at first query take restore
  rw [start, readUnary_prefix arity]
  exact widen (follow (follow (follow first query) take) restore) (by omega)

private theorem width_empty (w : Work) :
    machine.step (ready .width { w with word := [] }) = some ⟨none, .inl none, tapes { w with word := [] }⟩ := by
  prefix_step

private theorem missing_width (w : Work) (arity : readUnary w.word = none) :
    ∃ c, RunsIn (ready .width w) c (w.word.length + 1) ∧ c.l = none ∧ c.stk results = [] := by
  obtain ⟨word, padded, markers, reversed, candidate⟩ := w
  induction word generalizing markers reversed with
  | nil => exact ⟨_, one (width_empty ⟨[], padded, markers, reversed, candidate⟩), rfl, rfl⟩
  | cons b word ih =>
    cases b with
    | false => cases arity
    | true =>
      have missing : readUnary word = none := by
        cases h : readUnary word <;> simp_all [readUnary]
      obtain ⟨c, run, halt, empty⟩ := ih (true :: markers) (true :: reversed) missing
      have first := one (width_true ⟨word, padded, markers, reversed, candidate⟩)
      exact ⟨c, by simpa only [List.length_cons, Nat.add_comm 1 (word.length + 1)] using follow first run, halt, empty⟩

theorem run_missing_width (word padded : List Bool) (arity : readUnary word = none) :
    ∃ c, RunsIn (start word padded) c (word.length + 1) ∧ c.l = none ∧ c.stk results = [] :=
  missing_width { word := word, padded := padded } arity

end NPOracle.PaddedSATWitnessTM
