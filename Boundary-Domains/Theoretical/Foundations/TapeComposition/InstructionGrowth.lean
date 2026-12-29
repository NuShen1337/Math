import Statement.Foundations.TapeComposition.TapeCosts

/-! # A stack grows by at most the largest number of pushes on any active branch -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K Λ σ : Type} {Γ : K → Type}

theorem instruction_growth [DecidableEq K] (p : Stmt Γ Λ σ) (a : σ) (s : ∀ i, List (Γ i))
    (j : K) : ((stepAux p a s).stk j).length ≤ (s j).length + pushes p := by
  induction p generalizing a s with
  | push i f q ih =>
    rw [stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases e : j = i
    · subst j
      rw [Function.update_self,List.length_cons]
      omega
    · rw [Function.update_of_ne e]
      omega
  | peek i f q ih => exact ih _ _
  | pop i f q ih =>
    rw [stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases e : j = i
    · subst j
      rw [Function.update_self,List.length_tail]
      omega
    · rw [Function.update_of_ne e]
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    rw [stepAux,pushes]
    cases f a
    · exact (hq a s).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (hp a s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

theorem one_transition (M : FinTM2) (c d : M.Cfg) (h : M.step c = some d) (j : M.K) :
    (d.stk j).length ≤ (c.stk j).length + pushBound M := by
  let _ := M.ΛFin
  rcases c with ⟨_|a,x,s⟩
  · contradiction
  · change some (stepAux (M.m a) x s) = some d at h
    cases h
    have ha : pushes (M.m a) ≤ pushBound M := by
      exact Finset.le_sup (f := fun b => pushes (M.m b)) (Finset.mem_univ a)
    exact (instruction_growth (M.m a) x s j).trans (Nat.add_le_add_left ha _)

end BoundaryDomains.FiniteTape
