import Paper.AncestorBatch
import Paper.AncestorInvariant
import Theoretical.Machines.BitOracle.NPProgramBatch

namespace NPOracle.RankTruncation.Vector

open BitEmit RawSATBatch BitOracleTime TodaExistential.Timed SignedTree

/-- Each output coordinate is allowed its own graph, queries and support.
The budget charges only vertices that can reach the chosen support. -/
theorem oracle_projected (c d p : Polynomial Nat) (M : Positions c d → OracleMachine)
    (O : List Bool → Prop) (np : InNP O) (clock : OracleMachine.Timed (input c d) M)
    (valid : ∀ z, Respects (M z).graph ((M z).system O))
    (J : ∀ z, Transcript (M z).q) (mask : Writes (input c d) (fun z => List.ofFn (J z)))
    (reads : ∀ z v w, (∀ i, J z i = true → v i = w i) → (M z).output v = (M z).output w)
    (budget : ∀ z, Ancestor.cost (M z).graph (fun i =>
      @decide (∃ j, J z j = true ∧ Reaches (M z).graph i j) (Classical.propDecidable _))
      ≤ p.eval z.1.1.length) :
    ∃ L, InNP L ∧ ∃ post, WordBatch c (fun n => d.eval n * p.eval n) (ask c d p) post ∧
      ∀ w t, post w t (fun i => characteristic L (ask c d p w t i)) =
        List.ofFn fun i : Fin (d.eval w.length) => (M ⟨⟨w,t⟩,i⟩).answer O := by
  obtain ⟨S,width,U,eq⟩ := OracleMachine.uniform _ M np clock
  let D := fun z => (M z).compile S (width z)
  have ok (z) : (D z).Valid := by
    unfold Program.Valid D
    rw [eq]
    exact valid z
  have cost (z) : score (pathWeight ((D z).project (J z)).graph) ((D z).ancestorMask (J z))
      ≤ p.eval z.1.1.length := by
    refine le_trans (le_of_eq ?_) (budget z)
    unfold score Ancestor.cost
    apply congrArg total
    funext i
    change (if (D z).ancestorMask (J z) i then _ else 0) =
      indicator ((D z).ancestorMask (J z) i = true) (pathWeight ((D z).project (J z)).graph i)
    cases (D z).ancestorMask (J z) i <;> simp [indicator]
  obtain ⟨L,hL,post,batch,answers⟩ := projected c d p D J U ok mask reads cost
  refine ⟨L,hL,post,batch,fun w t => (answers w t).trans (congrArg List.ofFn ?_)⟩
  funext i
  unfold Program.answer D
  rw [eq]
  rfl

end NPOracle.RankTruncation.Vector
