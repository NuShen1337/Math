import Theoretical.Hierarchy.Advice.BatchReplayFinish
import Theoretical.Machines.BitOracle.BitTableSearch
import Theoretical.Hierarchy.Toda.TodaPaddedBatch

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BitOracleReplace



variable {X : Type} {s : X → List Bool} {n : X → Nat}

open BitOracleReplay.Batch

variable (A : PolynomialSATBatchDecision) {w : X → List Bool}

private theorem prefix_tape {m : X → Nat} (hm : Counts s m) (r : ∀ a, Transcript (n a))
    (hr : Writes s (fun a => List.ofFn (r a))) (fits : ∀ a, m a ≤ n a) :
    Writes s (fun a => List.ofFn (padCoinPrefix (fits a) (r a))) := by
  apply Writes.digits hm
  exact Tests.digit (f := fun z : Rows m => r z.1) (hr.row m)
    (fun z => z.2.castLE (fits z.1)) (Counts.column s m)

theorem tape_writer (hn : Counts s n) (hw : Writes s w) (r : ∀ a, Transcript (A.coins.eval (n a)))
    (hr : Writes s (fun a => List.ofFn (r a))) :
    Writes s (fun a => List.ofFn (tape A (n a) (w a) (r a))) := by
  have m := hw.length.eval A.coins
  refine Writes.decideCases (m.le (hn.eval A.coins)) ?_ ?_
  · refine (prefix_tape (m.reindex Subtype.val) (fun a => r a.val)
      (hr.reindex Subtype.val) (fun a => a.property)).eq fun a => ?_
    rw [tape,dite_eq_left a.property]
  · apply Writes.digits (m.reindex Subtype.val)
    exact (Tests.fixed _ false).same fun z => by rw [tape,dite_eq_right z.1.property]

theorem query_writer (hn : Counts s n) (hw : Writes s w) (r : ∀ a, Transcript (A.coins.eval (n a)))
    (hr : Writes s (fun a => List.ofFn (r a))) (i : ∀ a, Fin (slots A (n a)))
    (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => query A (n a) (w a) (r a) (i a)) := by
  obtain ⟨ht,hl⟩ := batch_writer A hw (fun a => tape A (n a) (w a) (r a)) (tape_writer A hn hw r hr)
  exact ht.wordAt hl hi

private theorem index_read {k : Nat} (bits : Transcript k) (i : Nat) :
    (List.ofFn bits)[i]?.getD false = if h : i < k then bits ⟨i,h⟩ else false := by
  by_cases h : i < k
  · rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn,Option.getD_some,dite_eq_left h]
  · rw [List.getElem?_eq_none (by simp; omega),dite_eq_right h]
    rfl

/-- This also covers answers that disagree on two copies of the same
query. As in the semantic simulator, the first occurrence wins. -/
theorem simulator_writer (hn : Counts s n) (hw : Writes s w) (r : ∀ a, Transcript (A.coins.eval (n a)))
    (hr : Writes s (fun a => List.ofFn (r a))) (bits : ∀ a, Transcript (slots A (n a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => (simulator A (n a)).output (w a) (r a) (bits a)) := by
  let t := fun a => tape A (n a) (w a) (r a)
  let oracle := fun a => lookup A (n a) (w a) (r a) (bits a)
  have ht := tape_writer A hn hw r hr
  obtain ⟨table,number⟩ := batch_writer A hw t ht
  refine finish_writer A.machine (hw.pair ht) (hw.length.eval A.time) oracle _ ?_ ?_
  · intro u q src hq
    have i := (table.pull Sigma.fst src).findWord (number.pull Sigma.fst src) hq
    exact ((hb.pull Sigma.fst src).bit i).same fun z => index_read _ _
  · intro a
    obtain ⟨c,log,stop,out⟩ := A.runs (oracle a) (w a) (t a)
    refine ⟨c,_,log,stop,?_⟩
    rw [BitOracleReplay.report,out]
    rfl

end NPOracle.TodaExistential.Timed.PaddedBatch
