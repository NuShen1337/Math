import Paper.EmptySearchModel
import Paper.FlipCount
import Theoretical.Witness.OrderedLayer
import Theoretical.Rank.RankRealization
import Paper.ExactFamilies

namespace NPOracle.EmptySearch

open EmptyIndependent OracleDiagonal
variable {n k : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {F : System n}

theorem positive_compatible (h : ∀ i j, ¬ G.neg i j) (x y : Transcript n) :
    Compatible G x y ↔ ∀ i, x i = true → y i = true := by
  refine ⟨fun hc => ?_,fun m i hi _ => m i hi⟩
  let rec mono (i : Fin n) (hx : x i = true) : y i = true := by
    apply hc i hx
    intro j
    exact ⟨fun _ => mono ⟨j.val,j.isLt.trans i.isLt⟩,fun e => (h i j e).elim⟩
  termination_by i.val
  decreasing_by exact j.isLt
  exact mono

theorem empty_actual (hf : Respects (empty n) F) :
    RankAtLeast (empty n) g F k ↔ cube g (run F) k := by
  have cert (x : Transcript n) : Certified F x ↔ ∀ i, x i = true → run F i = true := by
    constructor
    · exact fun a i hi => (run_spec F i).mpr (hf i _ _
        (fun _ => ⟨False.elim,False.elim⟩) (a i i.isLt hi))
    · exact fun a i _ hi => hf i _ _ (fun _ => ⟨False.elim,False.elim⟩)
        ((run_spec F i).mp (a i hi))
  rw [rank_certificate _ _ _ hf]
  simp only [TranscriptChain,positive_compatible (G := empty n) (fun _ _ => id),cert,cube]

theorem positive_global (h : ∀ i j, ¬ G.neg i j) :
    RankAtLeast G g (topSystem _) k ↔ RankAtLeast (empty n) g (topSystem _) k := by
  rw [rank_certificate G g (topSystem n) (fun _ _ _ _ _ => trivial),
    rank_certificate (empty n) g (topSystem n) (fun _ _ _ _ _ => trivial)]
  simp only [TranscriptChain,positive_compatible h,positive_compatible (G := empty n) (fun _ _ => id)]

theorem positive_bound (h : ∀ i j, ¬ G.neg i j) (hr : RankAtLeast G g F k) : k ≤ n := by
  have eq : WeightEquation G (fun _ => 1) := by
    intro i
    have no (j : Fin n) : ¬ Derived G i j := by
      rintro ⟨l,lt,neg,_⟩
      exact h l _ neg
    simp [indicator_false (no _),total_zero]
  simpa [total_const] using rank_le_score_span eq hr

theorem recover (hf : Respects (empty n) F) (g : Transcript n → Bool) :
    ((search n).trace (threshold g F)).length = n.log2+1 ∧
    IsRank (empty n) g F ((search n).eval (threshold g F)) := by
  refine ⟨(rankSearch_trace _ _ _).1,?_⟩
  obtain ⟨a,ha⟩ := rank_exists _ g _ hf
  have bound := positive_bound (G := empty n) (fun _ _ => id) ha.1
  have eq : threshold g F = fun k => decide (k ≤ a) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [threshold,decide_eq_true_eq]
    refine ⟨ha.2 k,fun hk => ?_⟩
    obtain ⟨_,_,levels⟩ := rank_levels ha
    have level := levels ⟨k,Nat.lt_succ_of_le hk⟩
    exact rank_monotone level.2.1 level.2.2.1
  unfold search
  rw [eq,rankSearch_ordered _ _ a (Nat.zero_le a)
    (by rw [Nat.zero_add]; exact lt_of_le_of_lt bound Nat.lt_log2_self)]
  exact ha

theorem empty_global :
    RankAtLeast (empty n) g (topSystem _) k ↔ cube g (fun _ => true) k := by
  have ht : run (topSystem n) = fun _ => true := by
    funext i
    exact (run_spec _ i).mpr trivial
  rw [empty_actual (F := topSystem n) (fun _ _ _ _ _ => trivial),ht]

theorem actual_global_gap (i : Fin n) :
    IsRank (empty n) (fun x => x i) (bottomSystem n) 0 ∧
    IsRank (empty n) (fun x => x i) (topSystem n) 1 := by
  refine ⟨?_,ExactFamilies.positive _ (fun _ _ => id) i⟩
  have hf : Respects (empty n) (bottomSystem n) := fun _ _ _ _ h => h
  obtain ⟨a,ha⟩ := rank_exists _ (fun x => x i) _ hf
  have hz : a = 0 := by
    by_contra! h
    obtain ⟨v,_,alt,_,bound⟩ := (empty_actual hf).mp ha.1
    have off (j : Fin (a+1)) : v j i = false := by
      cases e : v j i with
      | false => rfl
      | true => exact False.elim ((run_spec _ i).mp (bound j i e))
    exact alt ⟨0,by omega⟩ ((off _).trans (off _).symm)
  exact hz ▸ ha

end NPOracle.EmptySearch
