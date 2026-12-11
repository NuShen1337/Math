import Theoretical.Rank.KrentelTrace
import Theoretical.Machines.Core.HistoryFlag
import Theoretical.Machines.BitOracle.BitBatchSubstitutionModel

namespace NPOracle.BitOracleReplay

open BitOracleTime BitEmit BitQuerySubstitution

variable (M : Machine)

private theorem enumerate (c : M.base.Cfg) (xs : List Bool) :
    ((List.range xs.length).flatMap fun i =>
      if (M.queryAt ((xs.take i).foldl (advance M) c)).isSome then [xs[i]?.getD false] else []) =
      answersFrom M c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [List.take_zero,List.foldl_nil,List.getElem?_cons_zero,Option.getD_some,
      List.take_succ_cons,List.foldl_cons,List.getElem?_cons_succ,answersFrom]
    rw [← ih]
    by_cases h : (M.queryAt c).isSome = true <;> simp only [h,ite_true] <;> rfl

variable {X : Type} {s w past out : X → List Bool} {n b : X → Nat}

theorem answers_writer (hw : Writes s w) (hp : Writes s past) :
    Writes s (fun a => answersFrom M (initial M (w a)) (past a)) := by
  have i := Counts.index s
  have flag := Batch.history_flag M hw.liftIndex (hp.liftIndex.take i)
  have select := Writes.branch flag (hp.liftIndex.bit i) (Writes.fixed _ [])
  let f := fun a i => if (M.queryAt (replay M (w a) ((past a).take i))).isSome then
    [(past a)[i]?.getD false] else []
  exact (Writes.loop hp.length (f := f) select).eq fun a => enumerate M _ _

/-- Only the readout port changes. The replay instructions depend on
the supplied tick replies and never inspect the designated query port. -/
theorem full_writer (hw : Writes s w) (hp : Writes s past) :
    Writes s (fun a => ((replay M (w a) (past a)).stk M.base.k₁).map M.outputAlphabet) :=
  by
    let N := {M with queryStack := M.base.k₁, queryAlphabet := M.outputAlphabet}
    have eq : advance N = advance M := by
      funext c b
      obtain ⟨l,v,s⟩ := c
      cases l <;> rfl
    refine (Batch.result_writer N hw hp false).eq fun a => ?_
    unfold replay
    rw [eq]
    rfl

variable (O : List Bool → Prop)

private theorem recover {input : List Bool} {time width : Nat}
    (fit : (filtered M input (run (guarded M O input time))).length ≤ width)
    (pre : List Bool) (bit : Bool) (tail : List Bool)
    (eq : replies M O input time = pre ++ bit :: tail) :
    ((M.queryAt (replay M input pre)).isSome &&
      (List.ofFn (padded M input width (run (guarded M O input time))))[(answersFrom M (initial M input) pre).length]?.getD false) = bit := by
  cases h : M.queryAt (replay M input pre) with
  | none => simp [guarded_no M O input time pre bit tail eq h]
  | some word =>
    have e : filtered M input (run (guarded M O input time)) =
        answersFrom M (initial M input) pre ++ bit ::
          answersFrom M (advance M (replay M input pre) bit) tail := by
      change answersFrom M (initial M input) (replies M O input time) = _
      rw [eq,answers_append,answersFrom]
      unfold replay at h
      simp [h,replay]
    rw [e,List.length_append,List.length_cons] at fit
    have lt : (answersFrom M (initial M input) pre).length < width := by omega
    simp [lt,padded,e]

theorem replies_writer (hw : Writes s w) (hn : Counts s n)
    (fit : ∀ a, (filtered M (w a) (run (guarded M O (w a) (n a)))).length ≤ b a)
    (hpad : Writes s (fun a => List.ofFn (padded M (w a) (b a) (run (guarded M O (w a) (n a)))))) :
    Writes s (fun a => replies M O (w a) (n a)) := by
  let xs a := replies M O (w a) (n a)
  have len (a) : (xs a).length = n a := List.length_ofFn
  have all : Writes s (fun a => (xs a).take (n a)) := by
    refine Writes.boundedSteps hn hn (fun a i => (xs a).take i)
      ((Writes.fixed s []).eq (by simp)) ?_ (fun a i hi => by simp [len,hi])
    intro t src _ hp
    have word := hw.pull Sigma.fst src
    have flag := Batch.history_flag M word hp
    have count := (answers_writer M word hp).length
    have next := flag.and ((hpad.pull Sigma.fst src).bit count)
    refine (hp.append next).eq fun z => ?_
    let i := z.2.val
    have hi : i < (xs z.1).length := by rw [len]; exact z.2.isLt
    have eq : xs z.1 = (xs z.1).take i ++ (xs z.1)[i] :: (xs z.1).drop (i+1) := by
      rw [List.getElem_cons_drop,List.take_append_drop]
    rw [List.take_succ_eq_append_getElem hi]
    exact congrArg (fun bit => (xs z.1).take i ++ [bit]) (recover M O (fit z.1) _ _ _ eq)
  exact all.eq fun a => List.take_of_length_le (len a).le

theorem output_writer (hw : Writes s w) (hn : Counts s n) {qs : X → List (List Bool)}
    (log : ∀ a, TracedReturns M (characteristic O) (w a) (out a) (n a) (qs a))
    (budget : ∀ a, (qs a).length ≤ b a)
    (hpad : Writes s (fun a => List.ofFn (padded M (w a) (b a) (run (guarded M O (w a) (n a)))))) :
    Writes s out := by
  have fit (a) : (filtered M (w a) (run (guarded M O (w a) (n a)))).length ≤ b a := by
    obtain ⟨_,tr,halt,_⟩ := log a
    exact (filtered_length M O _ tr halt).trans_le (budget a)
  refine (full_writer M hw (replies_writer M O hw hn fit hpad)).eq fun a => ?_
  obtain ⟨c,tr,halt,result⟩ := log a
  rw [(guarded_within M O _ _ tr halt).1]
  exact result

end NPOracle.BitOracleReplay
