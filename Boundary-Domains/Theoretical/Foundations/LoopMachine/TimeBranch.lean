import Theoretical.Foundations.LoopMachine.RunBounds

/-! # A choice based on the top symbol of a stack -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

open Polynomial

variable {A : Type} {m : A → ℕ} {s t u : A → Store}

theorem Can.branch (i : ℕ) (b : Option Bool) (h : Can m s t) (g : Can m s u) :
    Can m s (fun x => if (s x i).head? = b then t x else u x) := by
  obtain ⟨c,p,hp⟩ := h
  obtain ⟨d,q,hq⟩ := g
  refine ⟨.branch i b c d,C 1+p+q,fun x => ?_⟩
  simp only [eval_add,eval_C]
  by_cases e : (s x i).head? = b
  · obtain ⟨k,hk,hc⟩ := hp x
    refine ⟨1+k,by omega,.branch ?_⟩
    simpa only [ite_eq_left e] using hc
  · obtain ⟨k,hk,hd⟩ := hq x
    refine ⟨1+k,by omega,.branch ?_⟩
    simpa only [ite_eq_right e] using hd

end BoundaryDomains.Bounded.Stack
