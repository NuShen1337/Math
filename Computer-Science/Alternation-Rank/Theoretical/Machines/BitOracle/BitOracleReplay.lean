import Theoretical.Machines.BitOracle.BitOracleReplayModel
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Hierarchy.Advice.AdaptiveSATTraceCursor
import Paper.Transcript
import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel

namespace NPOracle.BitOracleReplay

open Turing StateTransition BitOracleTime

variable (M : Machine)

private def tick (oracle : List Bool → Bool) (c : M.base.Cfg) := advance M c (oracle (query M c))

private theorem tick_eq (oracle : List Bool → Bool) {c d : M.base.Cfg} (step : M.step oracle c = some d) :
    tick M oracle c = d := by
  obtain ⟨l,r,t⟩ := c
  cases l with
  | none => cases step
  | some l =>
    cases e : M.calls l <;>
      simp [Machine.step,tick,advance,instruction,query,FinTM2.step,TM2.step,e] at step ⊢ <;>
      exact Option.some.inj step

private theorem tick_halt (oracle : List Bool → Bool) {c : M.base.Cfg} (stop : c.l = none) :
    tick M oracle c = c := by simp [tick,advance,stop]

private theorem trace_ticks (oracle : List Bool → Bool) {c d : M.base.Cfg} {n : Nat} {qs : List (List Bool)}
    (log : Trace (M.step oracle) M.queryAt c d n qs) : (tick M oracle)^[n] c = d := by
  induction log with
  | refl => rfl
  | next step _ ih => rw [Function.iterate_succ_apply,tick_eq M oracle step,ih]

private theorem prefix_ticks (language : List Bool → Prop) (input : List Bool) (n : Nat) (t : Transcript n)
    (correct : Runs (system M language input n) t) (j : Nat) (hj : j ≤ n) :
    replay M input ((List.ofFn t).take j) = (tick M (characteristic language))^[j] (initial M input) := by
  classical
  induction j with
  | zero => simp [replay]
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    have reply : t i = characteristic language (query M (replay M input ((List.ofFn t).take j))) := by
      apply Bool.eq_iff_iff.mpr
      rw [correct i]
      simp only [system, AdaptiveSATBlocks.history_word, characteristic, decide_eq_true_eq, i]
    have h : j < (List.ofFn t).length := by rw [List.length_ofFn]; exact hj
    have take : (List.ofFn t).take (j+1) = (List.ofFn t).take j ++ [t i] := by
      rw [List.take_succ_eq_append_getElem h, List.getElem_ofFn]
    rw [take, Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hj)]
    unfold replay
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, reply]
    rfl

/-- Replay using just the preceding canonical answers reaches the same
terminal configuration as the adaptive run, including when it halts early. -/
theorem replay_run (language : List Bool → Prop) (input : List Bool) (n : Nat) (c : M.base.Cfg)
    (ran : Nonempty (EvalsToInTime (M.step (characteristic language)) (initial M input) (some c) n))
    (halt : c.l = none) :
    replay M input (List.ofFn (run (system M language input n))) = c := by
  obtain ⟨_,k,bound,log⟩ := TraceWithin.of_run M.queryAt ran
  have ticks := prefix_ticks M language input n _ (run_spec _) n le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at ticks
  rw [ticks, ← Nat.sub_add_cancel bound, Function.iterate_add_apply, trace_ticks M _ log]
  exact Function.iterate_fixed (tick_halt M _ halt) _

theorem batch_inclusion (language : List Bool → Prop) (h : RawSATBatch.BPPWithSATBatch language) :
    BPPWithSAT language := by
  obtain ⟨alg,error⟩ := h
  refine ⟨alg.machine,alg.coins,alg.time,fun w => ⟨alg.output RawSATBatch.answerBit w,?_,error w⟩⟩
  intro tape
  obtain ⟨c,trace,halt,output⟩ := alg.runs RawSATBatch.answerBit w tape
  exact ⟨c,trace.to_run,halt,output⟩

end NPOracle.BitOracleReplay
