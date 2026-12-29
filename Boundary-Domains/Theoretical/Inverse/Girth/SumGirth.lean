import Theoretical.Inverse.Girth.SideEscape

/-! # Disjoint unions preserve the lower girth bound -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem sum_wide {J : SimpleGraph W} (hg : (r:ℕ∞) ≤ G.egirth)
    (hj : (r:ℕ∞) ≤ J.egirth) : (r:ℕ∞) ≤ (G ⊕g J).egirth := by
  apply girth_all_returns
  rintro (x|x) (y|y) e p hp
  · refine component_return (G:=G) Sum.inl Sum.inl_injective ?_ hg e p hp
    rintro u (v|v) h
    · exact ⟨v,h,rfl⟩
    simp [sum_adj] at h
  · simp [sum_adj] at e
  · simp [sum_adj] at e
  refine component_return (G:=J) Sum.inr Sum.inr_injective ?_ hj e p hp
  rintro u (v|v) h
  · simp [sum_adj] at h
  exact ⟨v,h,rfl⟩

end BoundaryDomains.Cubic
