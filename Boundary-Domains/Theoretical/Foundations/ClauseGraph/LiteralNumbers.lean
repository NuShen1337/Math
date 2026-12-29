import Statement.Foundations.ClauseGraph.ClauseInstances

/-! # Each literal occurrence has exactly one clause and one position within it -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

variable {m : ℕ}

theorem clause_val (i : Fin (m*3)) : (clause i).val = i.val/3 := by
  rw [clause,finProdFinEquiv_symm_apply]
  rfl

theorem clause_place (c : Fin m) (j : Fin 3) : clause (place c j) = c := by
  rw [clause,place,Equiv.symm_apply_apply]

theorem literal_position (i : Fin (m*3)) : ∃ j, place (clause i) j = i := by
  exact ⟨(finProdFinEquiv.symm i).2,finProdFinEquiv.apply_symm_apply i⟩

theorem adjacency (p : Formula) (i j : Fin (p.rows*3)) :
    (graph p).G.Adj i j ↔
      i ≠ j ∧ (clause i = clause j ∨
        (p.entry i).1 = (p.entry j).1 ∧ (p.entry i).2 ≠ (p.entry j).2) := by
  change edgeBit p i j = true ↔ _
  rw [edgeBit,decide_eq_true_eq,← clause_val,← clause_val,Fin.val_inj]

theorem vertices (p : Formula) : (graph p).n = 3*p.rows :=
  Nat.mul_comm _ _

end BoundaryDomains.ThreeCNF
