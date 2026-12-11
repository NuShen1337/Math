import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelect
import Theoretical.Machines.SAT.SATTraceCursorTM

namespace NPOracle.AdaptiveSATBlocks

open Turing StateTransition

private theorem fixed_flat_length (width : Nat) (rows : List (List Bool))
    (all : ∀ row ∈ rows, row.length = width) : rows.flatten.length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [all row List.mem_cons_self, ih (fun r hr => all r (List.mem_cons_of_mem _ hr)), Nat.add_comm]

theorem witness_suffix {slots width : Nat} (bank : Transcript (slots * width)) (i : Fin slots) :
    (List.ofFn bank).drop (i.val * width) =
      List.ofFn (readTable bank i) ++ (List.ofFn bank).drop ((i.val + 1) * width) := by
  let rows := List.ofFn fun j : Fin slots => List.ofFn (readTable bank j)
  let head := rows.take i.val
  let row := List.ofFn (readTable bank i)
  let tail := (rows.drop (i.val + 1)).flatten
  have inside : i.val < rows.length := by simpa only [rows, List.length_ofFn] using i.isLt
  have correct : rows[i.val] = row := by simp [rows, row]
  have split : List.ofFn bank = head.flatten ++ row ++ tail := by
    rw [AdaptiveSATRowSelect.table_as_rows]
    change rows.flatten = _
    have whole := List.take_append_drop i.val rows
    rw [List.drop_eq_getElem_cons inside, correct] at whole
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using congrArg List.flatten whole.symm
  have each : ∀ r ∈ head, r.length = width := by
    intro r belongs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ((List.take_sublist i.val rows).subset belongs)
    exact List.length_ofFn
  have prior : head.flatten.length = i.val * width := by
    rw [fixed_flat_length width head each]
    simp [head, rows]
  have first : (List.ofFn bank).drop (i.val * width) = row ++ tail := by
    rw [split, List.append_assoc]
    exact List.drop_left' prior
  have next : (List.ofFn bank).drop ((i.val + 1) * width) = tail := by
    rw [Nat.add_mul, Nat.one_mul, ← List.drop_drop, first]
    exact List.drop_left' (List.length_ofFn (f := readTable bank i))
  rw [next]
  exact first

theorem history_word {slots : Nat} (trace : Transcript slots) (i : Fin slots) :
    List.ofFn (history trace i) = (List.ofFn trace).take i.val := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take]
    exact (Nat.min_eq_left i.isLt.le).symm
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_ofFn]
    exact congrArg trace (Fin.ext rfl)

/-- Advance the cursor in a serialized row of claimed answers and fixed
witness blocks. The output history is exactly the history used by the
typed verifier at this coordinate. -/
theorem run_trace_cursor {slots width : Nat} (trace : Transcript slots) (bank : Transcript (slots * width)) (i : Fin slots) :
    let before := List.ofFn (history trace i)
    let word := List.ofFn trace
    let witnesses := List.ofFn bank
    SATTraceCursorTM.RunsIn
      (SATTraceCursorTM.start (word.drop i.val) (witnesses.drop (i.val * width)) before width)
      (SATTraceCursorTM.final (trace i) (word.drop (i.val + 1)) (witnesses.drop ((i.val + 1) * width)) before
        (List.ofFn (readTable bank i))) (SATTraceCursorTM.timeBound i.val width) := by
  let word := List.ofFn trace
  have present : i.val < word.length := by simpa only [word, List.length_ofFn] using i.isLt
  have answer : word[i.val] = trace i := by simp only [word, List.getElem_ofFn]
  have suffix : word.drop i.val = trace i :: word.drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons present, answer]
  have run := SATTraceCursorTM.run_next (trace i) (word.drop (i.val + 1)) ((List.ofFn bank).drop ((i.val + 1) * width))
    (List.ofFn (history trace i)) (List.ofFn (readTable bank i))
  rw [← suffix, ← witness_suffix bank i] at run
  simpa only [List.length_ofFn] using run

end NPOracle.AdaptiveSATBlocks
