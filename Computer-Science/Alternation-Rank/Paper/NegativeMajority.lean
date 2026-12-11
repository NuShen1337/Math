import Paper.NegativePPModel
import Paper.NegativeSharp
import Theoretical.Rank.RankBatchTail

namespace NPOracle.NegativeSharp

def majorityTest {n : Nat} (f : Transcript n → Bool) (k : Nat) (t : Transcript (n+1)) :=
  let z := RankTruncation.splitCoin n t
  decide (k = 0) || if z.2 then f z.1 else decide (k ≤ binaryValue z.1 + 1)

private theorem offset (m r : Nat) :
    (∑ i : Fin m, indicator (r ≤ i.val) 1) = m - r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases h : r ≤ m
    · rw [indicator_true h]; omega
    · rw [indicator_false h]; omega

/-- The extra branch contributes exactly one vote more than the offset
needed to make equality at a positive threshold a strict majority. -/
theorem majority_iff {n k : Nat} (f : Transcript n → Bool) (hk : k ≤ 2^n) :
    Fintype.card (Transcript (n+1)) < 2 * eventCount _ (fun t => majorityTest f k t = true) ↔
      k ≤ eventCount _ (fun t => f t = true) := by
  rw [Fintype.card_congr (codes (n+1)),Fintype.card_fin,pow_succ]
  cases k with
  | zero =>
    have h : eventCount _ (fun t => majorityTest f 0 t = true) =
        Fintype.card (Transcript (n+1)) := by simp [majorityTest,eventCount]
    rw [h,Fintype.card_congr (codes (n+1)),Fintype.card_fin,pow_succ]
    have := Nat.two_pow_pos n
    omega
  | succ r =>
    let e := (RankTruncation.splitCoin n).trans (Equiv.prodComm _ _)
    have eq : eventCount _ (fun t => majorityTest f (r+1) t = true) =
        eventCount (Bool × Transcript n) (fun z =>
          if z.1 then f z.2 = true else r ≤ binaryValue z.2) := by
      apply TodaVote.reindex e
      intro t
      change (decide (r+1 = 0) || if (e t).1 then f (e t).2 else
        decide (r+1 ≤ binaryValue (e t).2 + 1)) = true ↔ _
      cases h : (e t).1 <;> simp
    rw [eq,TodaVote.fiber,Fintype.sum_bool]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    rw [TodaVote.reindex (codes n) (p := fun x => r ≤ binaryValue x)
      (q := fun i => r ≤ i.val) (fun _ => Iff.rfl),
      TodaVote.total (fun i : Fin (2^n) => r ≤ i.val),offset]
    omega

end NPOracle.NegativeSharp
