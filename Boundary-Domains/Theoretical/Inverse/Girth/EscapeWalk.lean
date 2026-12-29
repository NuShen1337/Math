import Theoretical.Inverse.Girth.TrailCut

/-! # A short walk either stays in the old graph or reaches a new edge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem first_cross (G : SimpleGraph V) (p : H.Walk x y) :
    (∃ q : G.Walk x y, q.length = p.length) ∨
      ∃ a b, H.Adj a b ∧ ¬G.Adj a b ∧ s(a,b) ∈ p.edges ∧
        ∃ q : G.Walk x a, q.length < p.length := by
  induction p with
  | nil => exact Or.inl ⟨.nil,rfl⟩
  | @cons x u y e p ih =>
    by_cases he : G.Adj x u
    · rcases ih with ⟨q,hq⟩|⟨a,b,ha,hb,hs,q,hq⟩
      · exact Or.inl ⟨.cons he q,by simp [hq]⟩
      exact Or.inr ⟨a,b,ha,hb,by simp [hs],.cons he q,by simpa using hq⟩
    exact Or.inr ⟨x,u,e,he,by simp,.nil,by simp⟩

theorem mono_walk (p : G.Walk x y) (h : G ≤ H) :
    ∃ q : H.Walk x y, q.length = p.length ∧ q.edges = p.edges := by
  have he : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e hm =>
    edgeSet_mono h (p.edges_subset_edgeSet hm)
  exact ⟨p.transfer H he,length_transfer p he,edges_transfer p he⟩

end BoundaryDomains.Cubic
