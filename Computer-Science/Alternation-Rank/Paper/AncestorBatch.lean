import Paper.AncestorProgram
import Theoretical.Rank.RankVector
import Paper.Height

namespace NPOracle.RankTruncation

open BitEmit RawSATBatch BitOracleTime TodaExistential.Timed

theorem Program.project_bound (D : Program) (J : Transcript D.q) {k : Nat}
    (h : (D.project J).reaches k) :
    k ≤ score (pathWeight (D.project J).graph) (D.ancestorMask J) := by
  obtain ⟨H,v,_,flip,chain,valid⟩ := h
  let w := pathWeight (D.project J).graph
  have bound (i : Fin (k+1)) : i.val ≤ score w (v i) := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have le := chain i.castSucc i.succ (Nat.le_succ _)
      have cert : Certified (H i.succ) (v i.castSucc) :=
        fun j _ bit => le j _ (((valid i.castSucc).2.2 j).mp bit)
      have ne : v i.succ ≠ v i.castSucc := fun e => flip i (congrArg _ e.symm)
      exact (Nat.succ_le_succ ih).trans (drop_decreases (pathWeight_equation _)
        ⟨ne,H i.succ,(valid i.succ).1,(valid i.succ).2.2,cert⟩)
  refine (bound (Fin.last k)).trans (total_le ?_)
  intro j
  by_cases bit : v (Fin.last k) j = true
  · have r := valid (Fin.last k)
    have keep := ((D.project_system J j _).mp (r.2.1 j _ ((r.2.2 j).mp bit))).1
    simp [bit,keep,w]
  · simp [bit]

namespace Vector

theorem projected (c d p : Polynomial Nat) (D : Positions c d → Program)
    (J : ∀ z, Transcript (D z).q)
    (clock : Uniform (input c d) D) (valid : ∀ z, (D z).Valid)
    (mask : Writes (input c d) (fun z => List.ofFn (J z)))
    (reads : ∀ z v w, (∀ i, J z i = true → v i = w i) → (D z).output v = (D z).output w)
    (budget : ∀ z, score (pathWeight ((D z).project (J z)).graph) ((D z).ancestorMask (J z))
      ≤ p.eval z.1.1.length) :
    ∃ O, InNP O ∧ ∃ post, WordBatch c (fun n => d.eval n * p.eval n) (ask c d p) post ∧
      ∀ w t, post w t (fun i => characteristic O (ask c d p w t i)) =
        List.ofFn fun i : Fin (d.eval w.length) => (D ⟨⟨w,t⟩,i⟩).answer := by
  let B := fun z => (D z).project (J z)
  have small (z) : ¬(B z).reaches (p.eval z.1.1.length + 1) := fun h =>
    Nat.not_succ_le_self _ (((D z).project_bound (J z) h).trans (budget z))
  obtain ⟨run,O,np,eq⟩ := exact_vector c d p B (clock.project J mask)
    (fun z => (D z).project_valid _ (valid z)) small
  refine ⟨O,np,_,run,fun w t => (eq w t).trans (congrArg List.ofFn ?_)⟩
  funext i
  let z : Positions c d := ⟨⟨w,t⟩,i⟩
  exact ((D z).project_answer (J z) (valid z) (reads z)).symm

end Vector
end NPOracle.RankTruncation
