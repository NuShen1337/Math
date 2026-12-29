import Paper.Foundations.Reader.ReaderTables

/-! # Full cliques without the disagreement tests -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Classical Matrix.Norms.L2Operator

theorem cliques_alone :
    ∃ T : Table Vertex 1,
      (∀ p, Clique (T ∘ block p) ∧ totalRank (T ∘ block p) = 1) ∧
      (T (.inl (.r₁,false,false))).rank = 1 ∧
      (T (.inl (.r₁,true,false))).rank = 0 ∧ ¬Fits .complex edge 0 T := by
  let T : Table Vertex 1 := Sum.elim
    (fun x => if x.2 = (false,false) then 1 else 0) (fun _ => 0)
  let a : Slot := .inl (false,false)
  have h (p : Prompt) : Clique (T ∘ block p) ∧ totalRank (T ∘ block p) = 1 := by
    have he : T ∘ block p = fun i => if i = a then 1 else 0 := by
      funext i
      cases i <;> simp [T,block,a]
    rw [he]
    have hc : Clique (fun i => if i = a then (1 : Square 1) else 0) := by
      constructor
      · intro i
        split
        · exact projection_one _
        · exact projection_zero _
      · intro i j hij
        by_cases hi : i = a
        · subst i
          simp [Ne.symm hij]
        · simp [hi]
    exact ⟨hc,hc.full_iff.mpr (by simp)⟩
  have hi : (T (.inl (.r₁,false,false))).rank = 1 := by simp [T]
  have hj : (T (.inl (.r₁,true,false))).rank = 0 := by simp [T]
  refine ⟨T,h,hi,hj,fun ht => ?_⟩
  have hr := (reader_read ht (fun p => (h p).2)).1
  rw [hi,hj] at hr
  exact one_ne_zero hr

end BoundaryDomains.Reader
