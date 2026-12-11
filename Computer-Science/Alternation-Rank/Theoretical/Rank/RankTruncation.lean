import Theoretical.Rank.RankTruncationModel
import Theoretical.Rank.RankQueries
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.RankTruncation

open BatchAdvice

variable {n p r : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}

theorem threshold_iff (h : IsRank G g H r) (i : Fin (p+1)) :
    thresholds p r i = true ↔ RankAtLeast G g H (i.val+1) := by
  rw [thresholds,decide_eq_true_eq]
  constructor
  · intro lt
    obtain ⟨F,_,levels⟩ := rank_levels h
    have e := levels ⟨i.val + 1,Nat.lt_succ_of_le lt⟩
    exact rank_monotone e.2.1 e.2.2.1
  · exact h.2 _

private theorem total (k r : Nat) :
    (∑ i : Fin k, if i.val < r then (1 : Nat) else 0) = min k r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    split <;> omega

theorem count (p r : Nat) : countBits (thresholds p r) = min (p+1) r := by
  simp only [countBits,List.sum_ofFn,thresholds,decide_eq_true_eq,total]

theorem last (p r : Nat) : thresholds p r (Fin.last p) = true ↔ p < r := by
  simp [thresholds]

theorem readout (hH : Respects G H) (h : IsRank G g H r)
    (reply : Transcript (p+1))
    (correct : ∀ i, reply i = true ↔ RankAtLeast G g H (i.val+1)) (fair : Bool) :
    (reply (Fin.last p) = true ↔ p < r) ∧
      result (g (zeroTranscript n)) reply fair = if p < r then fair else g (run H) := by
  have eq : reply = thresholds p r :=
    funext fun i => Bool.eq_iff_iff.mpr ((correct i).trans (threshold_iff h i).symm)
  rw [eq]
  refine ⟨last p r,?_⟩
  simp only [result,last,count]
  split
  · rfl
  · rw [min_eq_right (by omega),rank_output hH h]

end NPOracle.RankTruncation
