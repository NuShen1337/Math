import Theoretical.Inverse.Girth.VertexCopies

/-! # Projecting a walk along an embedding closed under neighbors -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {J : SimpleGraph W}

theorem component_walk (f : V → W)
    (hc : ∀ x y, J.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    {i j : W} (p : J.Walk i j) (hi : f x = i) :
    ∃ y, f y = j ∧ ∃ q : G.Walk x y, q.length = p.length ∧
      ∀ u v, s(u,v) ∈ q.edges → s(f u,f v) ∈ p.edges := by
  induction p generalizing x with
  | nil => exact ⟨x,hi,.nil,rfl,by simp⟩
  | @cons i a b e p ih =>
    subst i
    obtain ⟨z,g,rfl⟩ := hc x a e
    obtain ⟨y,eq,q,hl,hq⟩ := ih (x:=z) rfl
    refine ⟨y,eq,.cons g q,by simp [hl],?_⟩
    intro u v h
    simp only [edges_cons,List.mem_cons] at h ⊢
    exact h.imp (congrArg (Sym2.map f)) (hq u v)

theorem component_return (f : V → W) (hf : Function.Injective f)
    (hc : ∀ x y, J.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    (hr : (r:ℕ∞) ≤ G.egirth) (e : G.Adj x y) (p : J.Walk (f x) (f y))
    (hp : s(f x,f y) ∉ p.edges) : r ≤ p.length+1 := by
  obtain ⟨z,eq,q,hl,hq⟩ := component_walk f hc p rfl
  have he := hf eq
  subst z
  rw [← hl]
  exact return_bound hr e q (fun h => hp (hq _ _ h))

end BoundaryDomains.Cubic
