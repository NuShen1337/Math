import Theoretical.Machines.SAT.SATClaimRowTMStep
import Theoretical.Hierarchy.Advice.AdaptiveSATTraceCursor
import Theoretical.Hierarchy.Advice.AdaptiveSATTraceWord

namespace NPOracle.SATClaimRowTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private def failed (G : Generator) (word tape : List Bool) {n width : Nat}
    (trace : Transcript n) (witness : Fin n → Transcript width) (i : Fin n) : Bool :=
  trace i && !((RawSATBatch.paddedCircuit width (G.query (frame word tape)
    (List.ofFn (history trace i)))).eval (witness i))

private theorem run_from (G : Generator) (word tape rest : List Bool) {n width : Nat}
    (trace : Transcript n) (witness : Fin n → Transcript width)
    (fits : ∀ i, (G.query (frame word tape) (List.ofFn (history trace i))).length ≤ width)
    (pos count : Nat) (size : pos + count = n) (bad : Bool) :
    let bits := List.ofFn trace
    let rows := List.ofFn fun j => List.ofFn (witness j)
    RunsIn G (ready G word tape (bits.drop pos) ((rows.drop pos).flatten ++ rest) (bits.take pos) width bad)
      (final G word tape bits rest width (bad || ((List.finRange n).drop pos).any (failed G word tape trace witness)))
      (count * stepTime G word.length tape.length n width + 1) := by
  let bits := List.ofFn trace
  let rows := List.ofFn fun j => List.ofFn (witness j)
  let test := failed G word tape trace witness
  let cost := stepTime G word.length tape.length n width
  have bLen : bits.length = n := List.length_ofFn
  have rLen : rows.length = n := List.length_ofFn
  have iLen : (List.finRange n).length = n := List.length_finRange
  induction count generalizing pos bad with
  | zero =>
    have endPos : pos = n := by omega
    subst pos
    have bEnd := List.drop_of_length_le bLen.le
    have bAll := List.take_of_length_le bLen.le
    have rEnd := List.drop_of_length_le rLen.le
    have iEnd := List.drop_of_length_le iLen.le
    dsimp only
    rw [bEnd, bAll, rEnd, iEnd]
    simpa only [List.flatten_nil, List.nil_append, List.any_nil, Bool.or_false, Nat.zero_mul, Nat.zero_add] using
      one G (finish G word tape rest bits width bad)
  | succ count ih =>
    let i : Fin n := ⟨pos, by omega⟩
    have bPos : pos < bits.length := by omega
    have rPos : pos < rows.length := by omega
    have iPos : pos < (List.finRange n).length := by omega
    have bit : bits[pos] = trace i := by simp only [bits, List.getElem_ofFn, i]
    have row : rows[pos] = List.ofFn (witness i) := by simp only [rows, List.getElem_ofFn, i]
    have idx : (List.finRange n)[pos] = i := by rw [List.getElem_finRange]; exact Fin.ext rfl
    have nextBits : bits.drop pos = trace i :: bits.drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons bPos, bit]
    have nextWitness : (rows.drop pos).flatten ++ rest =
        List.ofFn (witness i) ++ ((rows.drop (pos + 1)).flatten ++ rest) := by
      rw [List.drop_eq_getElem_cons rPos, row, List.flatten_cons, List.append_assoc]
    have nextPrefix : bits.take (pos + 1) = bits.take pos ++ [trace i] := by
      rw [List.take_succ_eq_append_getElem bPos, bit]
    have prefixEq : List.ofFn (history trace i) = bits.take pos := history_word trace i
    have nextTest : ((List.finRange n).drop pos).any test =
        (test i || ((List.finRange n).drop (pos + 1)).any test) := by
      rw [List.drop_eq_getElem_cons iPos, idx, List.any_cons]
    have first := run_step G word tape (bits.drop (pos + 1)) ((rows.drop (pos + 1)).flatten ++ rest)
      (List.ofFn (history trace i)) (trace i) bad (calls := n) (by rw [List.length_ofFn]; exact i.isLt.le)
      (witness i) (fits i)
    change RunsIn G (ready G word tape (trace i :: bits.drop (pos + 1))
      (List.ofFn (witness i) ++ ((rows.drop (pos + 1)).flatten ++ rest)) (List.ofFn (history trace i)) width bad)
      (ready G word tape (bits.drop (pos + 1)) ((rows.drop (pos + 1)).flatten ++ rest)
        (List.ofFn (history trace i) ++ [trace i]) width (bad || test i)) cost at first
    rw [prefixEq, ← nextPrefix, ← nextBits, ← nextWitness] at first
    have remaining := ih (pos + 1) (by omega) (bad || test i)
    have whole := follow G first remaining
    have time : cost + (count * cost + 1) = (count + 1) * cost + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    change RunsIn G _ (final G word tape bits rest width (bad || ((List.finRange n).drop pos).any test))
      ((count + 1) * cost + 1)
    rw [nextTest, ← Bool.or_assoc, ← time]
    exact whole

/-- Scan all claims and consume just this row of witnesses. The saved
input, coin tape and reversed transcript can be reused for the output
computation. The witness suffix may contain arbitrarily many later rows. -/
theorem run_row (G : Generator) (word tape rest : List Bool) {n width : Nat}
    (trace : Transcript n) (witness : Fin n → Transcript width)
    (fits : ∀ i, (G.query (frame word tape) (List.ofFn (history trace i))).length ≤ width) :
    RunsIn G (start G word tape (List.ofFn trace) ((List.ofFn fun i => List.ofFn (witness i)).flatten ++ rest) width)
      (final G word tape (List.ofFn trace) rest width
        (!(List.finRange n).all fun i => !(trace i) ||
          (RawSATBatch.paddedCircuit width (G.query (frame word tape) (List.ofFn (history trace i)))).eval (witness i)))
      (timeBound G word.length tape.length n width) := by
  have run := run_from G word tape rest trace witness fits 0 n (Nat.zero_add _) false
  simp only [List.drop_zero, List.take_zero, Bool.false_or] at run
  have result : ((List.finRange n).any (failed G word tape trace witness)) =
      (!(List.finRange n).all fun i => !(trace i) ||
        (RawSATBatch.paddedCircuit width (G.query (frame word tape) (List.ofFn (history trace i)))).eval (witness i)) := by
    unfold failed
    simp only [List.not_all_eq_any_not, Bool.not_or, Bool.not_not]
  rw [result] at run
  exact run

open Polynomial in
theorem eval_rowTime (G : Generator) (coins calls : Polynomial Nat) (length : Nat) :
    (rowTime G coins calls).eval length =
      timeBound G length (coins.eval length) (calls.eval length) (uniformLayout G coins calls length).witness := by
  simp only [rowTime, timeBound, stepTime, SATClaimStepTM.timeBound, SATTraceCursorTM.timeBound, copyTime,
    eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_occurrenceTime, uniformLayout]
  ring

private theorem verify_at_copy (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (copy : Fin s.copies) (j : Fin s.calls)
      (a : Transcript s.witness),
    let i := repeatedIndex copy j
    verify s (uniformQuery G coins calls word) tapes i (history trace i) a =
      (RawSATBatch.paddedCircuit s.witness (G.query (frame word (tapeWord (tapes copy)))
        (List.ofFn (history (repeatedTranscript trace copy) j)))).eval a := by
  dsimp only
  intro tapes trace copy j a
  have localPast := history_is_local_prefix trace (repeatedIndex copy j)
  dsimp only at localPast
  have idx : finProdFinEquiv.symm (repeatedIndex copy j) = (copy,j) := finProdFinEquiv.symm_apply_apply _
  conv at localPast =>
    rhs
    rw [idx]
    dsimp only
    rw [← history_word (repeatedTranscript trace copy) j]
  unfold verify uniformQuery
  dsimp only
  rw [localPast, idx]

/-- For any repetition in the amplified computation, the row machine
computes the exact failed-claim disjunct of the matrix on that copy.
The bound depends on the original word length alone. -/
theorem run_uniform_row (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (yes : Fin s.slots → Transcript s.witness)
      (copy : Fin s.copies) (rest : List Bool),
    let random := tapeWord (tapes copy)
    let bits := List.ofFn (repeatedTranscript trace copy)
    let cert := (List.ofFn fun j : Fin s.calls => List.ofFn (yes (repeatedIndex copy j))).flatten
    let ok := fun j : Fin s.calls => let i := repeatedIndex copy j
      !(trace i) || verify s (uniformQuery G coins calls word) tapes i (history trace i) (yes i)
    Nonempty (EvalsToInTime (machine G).step (start G word random bits (cert ++ rest) s.witness)
      (some (final G word random bits rest s.witness (!(List.finRange s.calls).all ok)))
      ((rowTime G coins calls).eval word.length)) := by
  dsimp only
  intro tapes trace yes copy rest
  let s := uniformLayout G coins calls word.length
  let random := tapeWord (tapes copy)
  let witness (j : Fin s.calls) := yes (repeatedIndex copy j)
  have fits (j : Fin s.calls) : (G.query (frame word random)
      (List.ofFn (history (repeatedTranscript trace copy) j))).length ≤ s.witness :=
    uniform_query_bound G coins calls word (tapes copy) j (history (repeatedTranscript trace copy) j)
  have run := run_row G word random rest (repeatedTranscript trace copy) witness fits
  have sz : random.length = coins.eval word.length := List.length_ofFn
  rw [sz] at run
  rw [eval_rowTime]
  simp only [verify_at_copy G coins calls word]
  exact run

end

end NPOracle.SATClaimRowTM
