import Theoretical.Rank.KrentelTraceModel
import Theoretical.Machines.Core.HistoryReplay
import Paper.Activation

namespace NPOracle.BitOracleReplay

open BitOracleTime

variable (M : Machine)

theorem answers_length (c : M.base.Cfg) (xs : List Bool) :
    (answersFrom M c xs).length = (callsFrom M c xs).length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases e : M.queryAt c <;> simp [answersFrom,callsFrom,e,ih]

theorem answers_append (c : M.base.Cfg) (xs ys : List Bool) :
    answersFrom M c (xs ++ ys) = answersFrom M c xs ++
      answersFrom M (xs.foldl (advance M) c) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases e : M.queryAt c <;> simp [answersFrom,e,ih]

variable (O : List Bool → Prop) (input : List Bool) {n b : Nat}

theorem filtered_length {c : M.base.Cfg} {qs : List (List Bool)}
    (log : TraceWithin (M.step (characteristic O)) M.queryAt (initial M input) c n qs)
    (halt : c.l = none) :
    (filtered M input (run (guarded M O input n))).length = qs.length := by
  rw [filtered,answers_length,← (guarded_within M O input n log halt).2]
  rfl

private theorem at_call (x : Transcript n) (i : Fin n)
    (h : (M.queryAt (replay M input (List.ofFn (history x i)))).isSome = true) :
    ∃ tail, filtered M input x =
      filtered M input (history x i) ++ x i :: tail := by
  have bound : i.val < (List.ofFn x).length := by simp
  have e : List.ofFn x = List.ofFn (history x i) ++ x i :: (List.ofFn x).drop (i.val+1) := by
    rw [AdaptiveSATBlocks.history_word,← show (List.ofFn x)[i.val] = x i from List.getElem_ofFn bound,
      List.getElem_cons_drop, List.take_append_drop]
  unfold filtered
  rw [e,answers_append]
  unfold replay at h
  rw [answersFrom,ite_eq_left h]
  exact ⟨_,rfl⟩

/-- A first disagreement must be an issued call. Its position fits within
the true budget even when later false negatives lead to more queries. -/
theorem padded_strict {x : Transcript n}
    (cert : Certified (guarded M O input n) x)
    (bound : (filtered M input (run (guarded M O input n))).length ≤ b)
    (ne : x ≠ run (guarded M O input n)) :
    binaryValue (padded M input b x) <
      binaryValue (padded M input b (run (guarded M O input n))) := by
  let y := run (guarded M O input n)
  have ok : Runs (guarded M O input n) y := run_spec _
  obtain ⟨i,diff,same⟩ := first_disagreement ne
  have no : x i = false := by
    cases h : x i with
    | false => rfl
    | true => exact (diff (h.trans ((ok i).mpr (same ▸ cert i i.isLt h)).symm)).elim
  have yes : y i = true := by
    cases h : y i with
    | true => rfl
    | false => exact (diff (no.trans h.symm)).elim
  have call : (M.queryAt (replay M input (List.ofFn (history y i)))).isSome = true :=
    ((ok i).mp yes).1
  obtain ⟨ys,ey⟩ := at_call M input y i call
  obtain ⟨xs,ex⟩ := at_call M input x i (by rw [same]; exact call)
  rw [same,no] at ex
  rw [yes] at ey
  change (filtered M input y).length ≤ b at bound
  rw [ey,List.length_append,List.length_cons] at bound
  let p := filtered M input (history y i)
  change filtered M input x = p ++ false :: xs at ex
  change filtered M input y = p ++ true :: ys at ey
  let j : Fin b := ⟨p.length,by unfold p; omega⟩
  change binaryValue _ < binaryValue (padded M input b y)
  apply binary_rises (i := j)
  · simp [padded,ex,j,p]
  · simp [padded,ey,j,p]
  · funext k
    have lt : k.val < p.length := k.isLt
    unfold history padded
    simp only [ex,ey,List.getElem?_append_left lt]

theorem padded_max {x : Transcript n} {c : M.base.Cfg} {qs : List (List Bool)}
    (log : TraceWithin (M.step (characteristic O)) M.queryAt (initial M input) c n qs)
    (halt : c.l = none) (budget : qs.length ≤ b)
    (cert : Certified (guarded M O input n) x) :
    binaryValue (padded M input b x) ≤ binaryValue (padded M input b (run (guarded M O input n))) ∧
    (binaryValue (padded M input b x) = binaryValue (padded M input b (run (guarded M O input n))) ↔
      x = run (guarded M O input n)) := by
  by_cases eq : x = run (guarded M O input n)
  · simp [eq]
  have lt := padded_strict M O input cert ((filtered_length M O input log halt).trans_le budget) eq
  exact ⟨lt.le,iff_of_false lt.ne eq⟩

end NPOracle.BitOracleReplay
