import Theoretical.Hierarchy.Advice.PrefixTesterModel
import Theoretical.Hierarchy.Advice.PrefixSearch
import Theoretical.Hierarchy.Toda.TodaBatch
import Theoretical.Machines.BitOracle.BitOracleAmplification

namespace NPOracle.PrefixSearch.Tester

open BitOracleTime BitOracleRepeat BitOracleReplay RawSATBatch Polynomial
  TodaExistential.Timed

variable (P : Tester) (R : Task)

/-- Amplification uses the whole framed request length as the error
budget, so the same machine works at every stage and input length. -/
theorem amplified (h : BPPWithSAT R.extendible) : ∃ A : Tester, A.Runs ∧ A.Accurate R := by
  have pos : ∀ n : Nat, 0 < (C 3 * (X + 1) : Polynomial Nat).eval n := by
    intro n
    simp only [eval_mul,eval_C,eval_add,eval_X,eval_one]
    omega
  obtain ⟨M,p,t,all⟩ := amplify _ h _ pos
  choose out run err using all
  refine ⟨⟨M,p,t,out⟩,run,fun q => ?_⟩
  simpa only [eval_mul,eval_C,eval_add,eval_X,eval_one] using err q

theorem call (h : P.Runs) (q : List Bool) {n : Nat} (e : q.length = n)
    (t : Transcript (P.coins.eval n)) :
    DecidesOn P.machine answerBit (beforeInput q t) (P.time.eval n) (P.oracle (n := n) t q) := by
  subst n
  unfold oracle
  rw [dite_eq_left rfl]
  exact h q t

theorem local_error (acc : P.Accurate R) (w q : List Bool) (e : q.length = R.size w) :
    3 * R.width w * eventCount (Transcript (P.coins.eval (R.size w)))
      (fun t => P.oracle (n := R.size w) t q ≠ characteristic R.extendible q) ≤
        Fintype.card (Transcript (P.coins.eval (R.size w))) := by
  have le : R.width w ≤ q.length + 1 := by rw [e,Task.size]; omega
  rw [← e]
  simp only [oracle,Fin.cast_refl]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans (acc q)

theorem reliable (acc : P.Accurate R) {L : List Bool → Prop} (h : R.Defines L) :
    P.Reliable R L := by
  intro w
  obtain ⟨total,sound⟩ := h w
  exact ⟨fun _ => R.safe w sound _,R.failure w total sound _ (P.local_error R acc w)⟩

theorem resources (run : P.Runs) (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :
    let O := P.oracle (n := R.size w) t
    let queries := (R.tree w).trace O
    P.coins.eval (R.size w) = (P.randomBits R).eval w.length ∧
    (queries.map fun q => P.time.eval q.length).sum = (P.subroutineTime R).eval w.length ∧
    ∀ q ∈ queries, DecidesOn P.machine answerBit (beforeInput q t) (P.time.eval (R.size w)) (O q) := by
  intro O queries
  have shape := R.tree_size w O
  have all : ∀ q ∈ queries, q.length = R.size w := shape.2.2
  have eq : (queries.map fun q => P.time.eval q.length) = List.replicate queries.length
      (P.time.eval (R.size w)) := by
    rw [← List.map_const']
    exact List.map_congr_left fun q hq => congrArg P.time.eval (all q hq)
  refine ⟨?_,?_,fun q hq => P.call run q (all q hq) t⟩
  · simp only [randomBits,eval_comp,eval_add,eval_one,eval_X,Task.size,Task.width]
  · rw [eq,List.sum_replicate,smul_eq_mul]
    have len : queries.length = R.width w := shape.2.1
    simp only [len,subroutineTime,eval_comp,eval_mul,eval_add,eval_one,eval_X,Task.size,Task.width]

theorem of_batch_parity (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (hp : InPH R.extendible) {L : List Bool → Prop} (defn : R.Defines L) :
    ∃ A : Tester, A.Runs ∧ A.Accurate R ∧ A.Reliable R L := by
  obtain ⟨A,r,a⟩ := amplified R (bpp_np_iff_sat.mp (batch_upper (batch_ph h hp)))
  exact ⟨A,r,a,A.reliable R a defn⟩

end NPOracle.PrefixSearch.Tester
