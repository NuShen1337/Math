import Theoretical.Hierarchy.Advice.AdaptiveBitReplay
import Theoretical.Hierarchy.Advice.RandomQueryClosure

namespace NPOracle.AdaptiveBit

open BitOracleTime BitOracleReplay BitEmit PrefixSearch SATQueryCertificate RawSATBatch
  TodaExistential.Timed Polynomial BitOracleRepeat

theorem preimage {K : List Bool → Prop} (h : BPPWithSAT K) (G : Generator) :
    BPPWithSAT (fun q => K (G.generate q)) := by
  have word : Writes (fun q => frame q []) id :=
    (read_frame (w := id) (r := fun _ => []) (Writes.input (fun q => frame q []))).1
  obtain ⟨H,hH⟩ := word.map (g := G.generate) ⟨G,rfl⟩
  refine RandomQuery.closed _ _ ⟨H,0,fun q => ?_⟩ h
  have eq (t : Transcript ((0 : Polynomial Nat).eval q.length)) :
      H.generate (beforeInput q t) = G.generate q := by
    have empty : List.ofFn t = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [beforeInput,empty]
    exact hH q
  have same : characteristic (fun q => K (G.generate q)) q = characteristic K (G.generate q) := rfl
  simp [eventCount,eq,same]

variable (P : Tester) (K : List Bool → Prop)

def Accurate : Prop := ∀ q : List Bool,
  3 * (q.length + 1) * eventCount (Transcript (P.coins.eval q.length))
    (fun t => P.out q t ≠ characteristic K q) ≤ Fintype.card (Transcript (P.coins.eval q.length))

theorem obtain_tester (h : BPPWithSAT K) : ∃ A : Tester, A.Runs ∧ Accurate A K := by
  have pos (n : Nat) : 0 < (C 3 * (X + 1) : Polynomial Nat).eval n := by
    simp only [eval_mul,eval_C,eval_add,eval_X,eval_one]
    omega
  obtain ⟨M,c,t,hM⟩ := amplify K h _ pos
  choose out run err using hM
  refine ⟨⟨M,c,t,out⟩,run,fun q => ?_⟩
  simpa only [eval_mul,eval_C,eval_add,eval_X,eval_one] using err q

/-- The same coin string can be used in all steps, even after an
erroneous answer. Only errors on the exact history need to be counted. -/
theorem error (h : Accurate P K) (R : PrefixSearch.Task) (w : List Bool) :
    3 * eventCount (Transcript (P.coins.eval (R.size w)))
      (fun t => (R.tree w).eval (characteristic K) ≠ Loop.candidate P R w t) ≤
      Fintype.card (Transcript (P.coins.eval (R.size w))) := by
  let Ω := Transcript (P.coins.eval (R.size w))
  let F := fun t : Ω => P.oracle (n := R.size w) t
  have shape := R.tree_size w (characteristic K)
  have local_bound (q : List Bool) (hq : q.length = R.size w) :
      3 * R.width w * eventCount Ω (fun t => F t q ≠ characteristic K q) ≤ Fintype.card Ω := by
    have le : R.width w ≤ q.length + 1 := by rw [hq,PrefixSearch.Task.size]; omega
    unfold F Ω
    rw [← hq]
    simp only [Tester.oracle,Fin.cast_refl]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans (h q)
  have bound := adaptive_coupling (R.tree w) (characteristic K) F (3 * R.width w)
    (fun _ => 1) (fun q hq => by
      rw [one_mul]
      exact (Nat.mul_le_mul_left _ (eventCount_mono fun _ e => Ne.symm e)).trans
        (local_bound q (shape.2.2 q hq)))
  have ones (xs : List (List Bool)) : (xs.map (fun _ => 1 : List Bool → Nat)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
  rw [ones,shape.2.1,Nat.mul_comm 3 (R.width w),Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.succ_pos _)

end NPOracle.AdaptiveBit
