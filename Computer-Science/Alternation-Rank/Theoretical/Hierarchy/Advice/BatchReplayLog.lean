import Theoretical.Hierarchy.Advice.BatchReplayProbe
import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel

namespace NPOracle.BitOracleReplay.Batch

open Turing BitOracleTime BitEmit SATQueryCertificate

variable (M : Machine)

def idle (c : M.base.Cfg) (k : Nat) :=
  (List.replicate k false).foldl (advance M) c

private theorem log_eq {c d : M.base.Cfg} {n : Nat} {qs : List (List Bool)}
    (path : Trace (M.step (fun _ => false)) M.queryAt c d n qs) (stop : d.l = none)
    {k : Nat} (time : n ≤ k) :
    ((List.range k).flatMap fun i => (M.queryAt (idle M c i)).toList) = qs := by
  induction path generalizing k with
  | refl c =>
    have h (i : Nat) : idle M c i = c := by
      induction i with
      | zero => rfl
      | succ i ih =>
        unfold idle at *
        rw [List.replicate_succ',List.foldl_append,ih]
        simp [advance,stop]
    simp [h,Machine.queryAt,stop]
  | @next a b c n qs step _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      have next : advance M a false = b := by
        obtain ⟨l,v,w⟩ := a
        cases l with
        | none => cases step
        | some l =>
          cases e : M.calls l <;>
            simp [Machine.step,advance,instruction,FinTM2.step,TM2.step,e] at step ⊢ <;>
            exact Option.some.inj step
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [idle,List.replicate_succ,List.foldl_cons,next]
      exact congrArg ((M.queryAt a).toList ++ ·) (ih stop (Nat.le_of_succ_le_succ time))

private theorem one (f : List Bool → List Bool) (c : M.base.Cfg) :
    (if (M.queryAt c).isSome then f (query M c) else []) = (M.queryAt c).toList.flatMap f := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => rfl
  | some l => cases e : M.calls l <;> simp [Machine.queryAt,query,e]

variable {X : Type} {s w : X → List Bool} {k : X → Nat} {qs : X → List (List Bool)}

theorem log_writer (hw : Writes s w) (hk : Counts s k)
    (runs : ∀ a, ∃ c, TraceWithin (M.step (fun _ => false)) M.queryAt
      (initial M (w a)) c (k a) (qs a) ∧ c.l = none)
    (f : List Bool → List Bool) (hf : Writes id f) :
    Writes s (fun a => (qs a).flatMap f) := by
  have t := Counts.index s
  have flag := flag_writer M hw.liftIndex t
  have val : Writes (indexedWord s) (fun z => query M (idle M (initial M (w z.1)) z.2)) :=
    result_writer M hw.liftIndex (false_writer t) false
  have select := Writes.branch flag (val.after (hf.reindex _)) (Writes.fixed _ [])
  let part := fun a i => (M.queryAt (idle M (initial M (w a)) i)).toList.flatMap f
  refine (Writes.loop hk (f := part) (select.eq fun _ => one M f _)).eq fun a => ?_
  obtain ⟨c,⟨_,bound,log⟩,stop⟩ := runs a
  rw [← log_eq M log stop bound,List.flatMap_assoc]

open RawSATBatch

theorem batch_writer (A : PolynomialSATBatchDecision) (hw : Writes s w)
    (r : ∀ a, Transcript (A.coins.eval (w a).length)) (hr : Writes s (fun a => List.ofFn (r a))) :
    Writes s (fun a => table (A.batch (w a) (r a))) ∧
    Counts s (fun a => (A.batch (w a) (r a)).length) := by
  have h := log_writer A.machine (w := fun a => beforeInput (w a) (r a))
    (qs := fun a => A.batch (w a) (r a)) (hw.pair hr) (hw.length.eval A.time)
    (fun a => by
      obtain ⟨c,log,stop,_⟩ := A.runs (fun _ => false) (w a) (r a)
      exact ⟨c,log,stop⟩)
  refine ⟨h (fun x => frame x []) ((Writes.input id).pair (Writes.fixed _ [])),
    (h (fun _ => [true]) (Writes.fixed _ _)).eq fun a => ?_⟩
  dsimp only
  generalize A.batch (w a) (r a) = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih,List.replicate_succ]

end NPOracle.BitOracleReplay.Batch
