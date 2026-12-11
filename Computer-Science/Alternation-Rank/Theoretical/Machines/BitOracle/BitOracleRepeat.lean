import Theoretical.Machines.BitOracle.BitOracleRepeatRound
import Theoretical.Hierarchy.Advice.UnframedMajorityCompose
import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelect
import Theoretical.Machines.SAT.RawSATBatchAmplifyModel

namespace NPOracle.BitOracleRepeat

open Turing StateTransition BitOracleTime Polynomial

noncomputable section

variable (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)

open BitOracleReplay RawSATBatch

private theorem finish (front v : List Bool) (n w : Nat) :
    ∃ c : Cfg M p r, RunsIn M p r O (ready M p r [] front n w 0 v) c (2*v.length+4) ∧
      c.l = none ∧ c.stk (tally M .answer) = UnframedMajorityTM.output v := by
  let P := tallyPhase M p r
  let frame := bank M (fun _ => []) [] front.reverse [] (pool n w 0) v
  let last := haltList UnframedMajorityTM.machine (UnframedMajorityTM.output v)
  let t := StackPhaseLink.place P frame last.stk
  let done : Cfg M p r := ⟨none,.inr (false,none),t⟩
  have inj : Function.Injective P.slot := fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
  have placed : StackPhaseLink.place P frame (initList UnframedMajorityTM.machine v).stk = frame := by
    apply StackPhaseLink.place_agrees P inj
    · intro k; cases k <;> rfl
    · exact fun _ _ => rfl
  have enter : (machine M p r).step O (ready M p r [] front n w 0 v) =
      some (StackPhaseLink.image P frame (initList UnframedMajorityTM.machine v)) := by
    have write : Function.update frame (counter M 1) [] = frame := by
      exact Function.update_eq_self (counter M 1) frame
    exact congrArg (fun s => some (⟨some (P.label .scan),.inr (false,none),s⟩ : Cfg M p r)) (write.trans placed.symm)
  have majority := local_run M p r O P inj (fun _ => rfl) (fun _ => rfl)
    UnframedMajorityTM.instructions (fun _ => rfl) frame (UnframedMajorityTM.unframed_majority_clock v)
  have leave : (machine M p r).step O (StackPhaseLink.image P frame last) = some done := rfl
  have run := follow M p r O (follow M p r O (one M p r O enter) majority) (one M p r O leave)
  refine ⟨done,widen M p r O run ?_,rfl,StackPhaseLink.place_here P inj frame last.stk .answer⟩
  simp only [UnframedMajorityTM.clock,eval_add,eval_mul,eval_ofNat,eval_X]; omega

private theorem rounds (word : List Bool) (time : Nat) (out : Transcript (p.eval word.length) → Bool)
    (qs : Transcript (p.eval word.length) → List (List Bool))
    (h : ∀ tape, Reports M O (beforeInput word tape) time (qs tape) (out tape))
    (ts : Fin (r.eval word.length) → Transcript (p.eval word.length))
    (ix : List (Fin (r.eval word.length))) (v : List Bool) :
    let n := word.length
    let f := frontWord word
    let src := ix.flatMap fun i => List.ofFn (ts i)
    let votes := ix.map fun i => out (ts i)
    RunsIn M p r O (ready M p r src f n (p.eval n) ix.length v)
      (ready M p r [] f n (p.eval n) 0 (votes.reverse ++ v))
      (ix.length * roundTime M f.length (p.eval n) time) (ix.flatMap fun i => qs (ts i)) := by
  induction ix generalizing v with
  | nil =>
    simp only [List.flatMap_nil,List.map_nil,List.length_nil,List.reverse_nil,List.nil_append,Nat.zero_mul]
    exact refl M p r O _
  | cons i ix ih =>
    have first := run_copy M p r O word.length ix.length v (frontWord word)
      (ix.flatMap fun j => List.ofFn (ts j)) (List.ofFn (ts i)) time (out (ts i)) (h (ts i))
    rw [List.length_ofFn] at first
    have full := follow M p r O first (ih (out (ts i)::v))
    simp only [List.flatMap_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm _ (roundTime M _ _ _)]
    exact full

/-- The full oracle transcript is the concatenation of the transcripts of
the independent copies. The scheduler, cleanup and vote cast no queries. -/
theorem run_tape_trace (time : Polynomial Nat) (word : List Bool) (out : Transcript (p.eval word.length) → Bool)
    (qs : Transcript (p.eval word.length) → List (List Bool))
    (h : ∀ tape, Reports M O (beforeInput word tape) (time.eval word.length) (qs tape) (out tape))
    (tape : Transcript (r.eval word.length * p.eval word.length)) :
    Reports (machine M p r) O (beforeInput word tape) ((clock M p r time).eval word.length)
      ((List.finRange (r.eval word.length)).flatMap fun i => qs (splitTapes tape i))
      (majorityVote out (splitTapes tape)) := by
  let ts := splitTapes tape
  let n := word.length
  let votes := List.ofFn (fun i => out (ts i))
  have first := prepare M p r O word (List.ofFn tape)
  have mid := rounds M p r O word (time.eval n) out qs h ts (List.finRange (r.eval n)) []
  dsimp only at first mid
  have flatten : (List.finRange (r.eval n)).flatMap (fun i => List.ofFn (ts i)) = List.ofFn tape := by
    rw [List.flatMap_def,← List.ofFn_eq_map]
    exact (AdaptiveSATRowSelect.table_as_rows tape).symm
  rw [flatten,List.length_finRange,← List.ofFn_eq_map,List.append_nil] at mid
  obtain ⟨c,last,stop,result⟩ := finish M p r O (frontWord word) votes.reverse n (p.eval n)
  rw [List.length_reverse,show votes.length = r.eval n from List.length_ofFn] at last
  have run := follow M p r O (follow M p r O first mid) last
  simp only [List.nil_append,List.append_nil] at run
  have init : initial (machine M p r) (beforeInput word tape) =
      initList (machine M p r).base (frontWord word ++ List.ofFn tape) := by
    exact congrArg (fun bits : List Bool => initList (machine M p r).base bits)
      (List.map_id (l := beforeInput word tape))
  refine ⟨c,?_,stop,?_⟩
  · rw [init]
    refine widen M p r O run ?_
    simp only [clock,eval_add,eval_mul,eval_X,eval_C,roundTime,front_length,n,le_refl]
  · change (c.stk (tally M .answer)).map id = _
    rw [List.map_id,result]
    simp only [UnframedMajorityTM.output,List.count_reverse,majorityVote,votes,ts]

/-- One fixed oracle machine for all lengths. The copy count and the coin
width are evaluated from the length of the unframed input. -/
theorem run_tape (time : Polynomial Nat) (word : List Bool) (out : Transcript (p.eval word.length) → Bool)
    (h : ∀ tape, DecidesOn M O (beforeInput word tape) (time.eval word.length) (out tape))
    (tape : Transcript (r.eval word.length * p.eval word.length)) :
    DecidesOn (machine M p r) O (beforeInput word tape) ((clock M p r time).eval word.length)
      (majorityVote out (splitTapes tape)) := by
  have traces (a : Transcript (p.eval word.length)) :
      ∃ qs, Reports M O (beforeInput word a) (time.eval word.length) qs (out a) := by
    obtain ⟨c,ran,halt,value⟩ := h a
    obtain ⟨qs,trace⟩ := TraceWithin.of_run M.queryAt ran
    exact ⟨qs,c,trace,halt,value⟩
  choose qs runs using traces
  obtain ⟨c,ran,halt,value⟩ := run_tape_trace M p r O time word out qs runs tape
  exact ⟨c,ran.to_run,halt,value⟩

end

end NPOracle.BitOracleRepeat
