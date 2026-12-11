import Theoretical.Machines.BitOracle.BitOracleRepeat
import Theoretical.Machines.SAT.RawSATBatchRepeat
import Theoretical.Witness.WitnessProbability

namespace NPOracle.BitOracleRepeat

open BitOracleTime BitOracleReplay RawSATBatch Polynomial

private theorem vote_as_count {w k : Nat} (out : Transcript w → Bool) (ts : Fin (2*k) → Transcript w) :
    majorityVote out ts = decide (k < BatchAdvice.countBits (fun i => out (ts i))) := by
  have eq := UnframedMajorityTM.output_on_toda_majority k (fun i => out (ts i))
  simp only [UnframedMajorityTM.output,List.cons.injEq,and_true] at eq
  exact eq.trans (by simp only [TodaExistential.majority,BatchAdvice.countBits,List.sum_ofFn])

/-- The distribution of the votes is the product distribution of the
single-run output, even when each run makes adaptive calls. -/
theorem error_bound {w : Nat} (out : Transcript w → Bool) (truth : Bool) (b : Nat) (hb : 0 < b)
    (error : 3 * eventCount (Transcript w) (fun tape => out tape ≠ truth) ≤ Fintype.card (Transcript w)) :
    let m := 2 * (8 * b)
    b * eventCount (Transcript (m*w)) (fun tape => majorityVote out (splitTapes tape) ≠ truth) ≤
      Fintype.card (Transcript (m*w)) := by
  let k := amplificationCopies b
  let e := splitTapes (copies := 2*k) (coins := w)
  let wrong := fun ts : Fin (2*k) → Transcript w => majorityVote out ts ≠ truth
  change b * eventCount _ (fun tape => wrong (e tape)) ≤ Fintype.card (Transcript ((2*k)*w))
  have same : eventCount _ (fun tape => wrong (e tape)) = eventCount _ wrong := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := wrong))]
  rw [same,Fintype.card_congr e,Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le hb).mp
  -- Only the induced Boolean vote is needed in the finite counting lemma.
  let vote : RawSimulator (Transcript w) 0 := ⟨fun _ _ i => Fin.elim0 i,fun _ tape _ => out tape⟩
  have h := repeat_output_budget vote [] truth b hb (fun _ => false) error
  simpa only [RawSimulator.repeat,vote,wrong,vote_as_count,k] using h

/-- Amplify with a single finite adaptive machine. A budget b(n) uses
16 b(n) independent executions on b(n) > 0, and yields error at most 1/b(n). -/
theorem amplify (language : List Bool → Prop) (h : BPPWithSAT language)
    (budget : Polynomial Nat) (positive : ∀ n, 0 < budget.eval n) :
    AtError language budget := by
  obtain ⟨M,p,time,hM⟩ := h
  let r : Polynomial Nat := C 2 * (C 8 * budget)
  refine ⟨machine M p r, r*p,clock M p r time,fun word => ?_⟩
  obtain ⟨out,ran,err⟩ := hM word
  rw [eval_mul]
  refine ⟨fun tape => majorityVote out (splitTapes tape),run_tape M p r answerBit time word out ran,?_⟩
  have count : r.eval word.length = 2*(8*budget.eval word.length) := by
    simp only [r,eval_mul,eval_C]
  rw [count]
  exact error_bound out _ _ (positive _) err

theorem arbitrary_error_iff (language : List Bool → Prop) :
    BPPWithSAT language ↔ ∀ budget : Polynomial Nat, (∀ n, 0 < budget.eval n) → AtError language budget := by
  refine ⟨amplify language,fun h => ?_⟩
  obtain ⟨M,p,time,hM⟩ := h (C 3) (by intro n; rw [eval_C]; decide)
  refine ⟨M,p,time,fun word => ?_⟩
  obtain ⟨out,ran,err⟩ := hM word
  rw [eval_C] at err
  exact ⟨out,ran,err⟩

end NPOracle.BitOracleRepeat
