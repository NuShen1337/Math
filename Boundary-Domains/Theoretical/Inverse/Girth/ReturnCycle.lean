import Theoretical.Inverse.Girth.TrailCut

/-! # Testing girth on the return walks for new edges -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem return_bound (h : (r:ℕ∞) ≤ G.egirth) (e : G.Adj x y) (p : G.Walk x y)
    (hp : s(x,y) ∉ p.edges) : r ≤ p.length + 1 := by
  have hh : (Walk.cons e.symm p.bypass).IsCycle :=
    (cons_isCycle_iff ..).mpr ⟨p.bypass_isPath,fun h₁ => hp (p.edges_bypass_subset_edges
      (by rwa [Sym2.eq_swap] at h₁))⟩
  have ht := h.trans hh.egirth_le_length
  rw [length_cons] at ht
  exact (ENat.natCast_le_natCast.mp ht).trans (Nat.succ_le_succ p.length_bypass_le_length)

theorem girth_by_returns (h : (r:ℕ∞) ≤ G.egirth)
    (hf : ∀ x y, H.Adj x y → ¬G.Adj x y → ∀ p : H.Walk x y, s(x,y) ∉ p.edges →
      r ≤ p.length+1) : (r:ℕ∞) ≤ H.egirth := by
  apply le_egirth.mpr
  intro a p hp
  by_cases he : ∀ e ∈ p.edges, e ∈ G.edgeSet
  · have hh := h.trans (hp.transfer he).egirth_le_length
    rwa [length_transfer] at hh
  push Not at he
  obtain ⟨e,he,hn⟩ := he
  obtain ⟨x,y,rfl,w,hw,hk,_⟩ := cut_cycle p hp he
  have hh := hf x y (p.edges_subset_edgeSet he) hn w hw
  rw [hk] at hh
  exact_mod_cast hh

theorem new_edge_girth (h : (r:ℕ∞) ≤ G.egirth)
    (he : ∀ u v, H.Adj u v → G.Adj u v ∨ s(u,v) = s(x,y))
    (hh : ∀ p : G.Walk x y, r ≤ p.length+1) : (r:ℕ∞) ≤ H.egirth := by
  apply girth_by_returns h
  intro u v hu hn p hp
  have hs := (he u v hu).resolve_left hn
  have hf : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hm
      exact (he a b (p.edges_subset_edgeSet hm)).resolve_right fun h' =>
        hp ((h'.trans hs.symm) ▸ hm)
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using hh (p.transfer G hf)
  · simpa using hh (p.transfer G hf).reverse

end BoundaryDomains.Cubic
