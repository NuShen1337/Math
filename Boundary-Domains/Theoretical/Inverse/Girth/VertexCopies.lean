import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Inverse.Girth.EdgeAvoid

/-! # Project a walk inside one copy, keeping track of every edge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {J : SimpleGraph W} {i j : V × W}

theorem layers_walk (p : (layers V J).Walk i j) :
    i.1 = j.1 ∧ ∃ q : J.Walk i.2 j.2, q.length = p.length ∧
      ∀ u v, s(u,v) ∈ q.edges → s((i.1,u),(i.1,v)) ∈ p.edges := by
  induction p with
  | nil => exact ⟨rfl,.nil,rfl,by simp⟩
  | @cons i k j e p ih =>
    obtain ⟨eq,q,hq,ht⟩ := ih
    refine ⟨e.1.trans eq,.cons e.2 q,by simp [hq],?_⟩
    intro u v h
    simp only [edges_cons, List.mem_cons] at h ⊢
    rcases h with h|h
    · left
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact congrArg (fun a => s(i,a)) (Prod.ext e.1 rfl)
      · rw [Sym2.eq_swap]
        exact congrArg (fun a => s(i,a)) (Prod.ext e.1 rfl)
    · right
      rw [e.1]
      exact ht _ _ h

theorem layers_wide (V : Type) (h : (r:ℕ∞) ≤ J.egirth) :
    (r:ℕ∞) ≤ (layers V J).egirth := by
  apply girth_all_returns
  intro x y e p hp
  obtain ⟨eq,q,hq,ht⟩ := layers_walk p
  rw [← hq]
  refine return_bound h e.2 q fun he => hp ?_
  have hh := ht x.2 y.2 he
  have e' : (x.1,y.2) = y := Prod.ext eq rfl
  rwa [e'] at hh

end BoundaryDomains.Cubic
