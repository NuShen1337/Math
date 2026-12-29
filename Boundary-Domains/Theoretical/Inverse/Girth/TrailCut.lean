import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # Cutting an arbitrary edge out of a trail -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem cut_trail {e : Sym2 V} (p : G.Walk a b) (hp : p.IsTrail) (hm : e ∈ p.edges) :
    ∃ u v : V, s(u,v) = e ∧ ∃ l : G.Walk a u, ∃ t : G.Walk v b,
      e ∉ l.edges ∧ e ∉ t.edges ∧ l.length + t.length + 1 = p.length ∧
      l.edges ⊆ p.edges ∧ t.edges ⊆ p.edges := by
  induction p with
  | nil => simp at hm
  | @cons a c b hac p ih =>
    obtain ⟨ht,he⟩ := (isTrail_cons hac p).mp hp
    rw [edges_cons,List.mem_cons] at hm
    rcases hm with rfl|hm
    · refine ⟨a,c,rfl,.nil,p,by simp,he,by simp,by simp,?_⟩
      exact List.subset_cons_of_subset _ (by exact List.Subset.refl _)
    obtain ⟨u,v,hu,l,t,h₁,h₂,h₃,h₄,h₅⟩ := ih ht hm
    refine ⟨u,v,hu,.cons hac l,t,?_,h₂,?_,?_,?_⟩
    · simp only [edges_cons,List.mem_cons,not_or]
      exact ⟨fun eq => he (eq ▸ hm),h₁⟩
    · simp only [length_cons]
      omega
    · rw [edges_cons,edges_cons]
      exact List.cons_subset_cons _ h₄
    · rw [edges_cons]
      exact List.subset_cons_of_subset _ h₅

theorem cut_cycle {e : Sym2 V} (p : G.Walk a a) (hp : p.IsCycle) (hm : e ∈ p.edges) :
    ∃ u v : V, s(u,v) = e ∧ ∃ w : G.Walk u v,
      e ∉ w.edges ∧ w.length + 1 = p.length ∧ w.edges ⊆ p.edges := by
  obtain ⟨u,v,hu,l,t,h₁,h₂,h₃,h₄,h₅⟩ := cut_trail p hp.isTrail hm
  refine ⟨v,u,(Sym2.eq_swap ..).trans hu,t.append l,?_,?_,?_⟩
  · simp [h₁,h₂]
  · simp [add_comm t.length,h₃]
  · rw [edges_append]
    exact List.append_subset.mpr ⟨h₅,h₄⟩

end BoundaryDomains.Cubic
