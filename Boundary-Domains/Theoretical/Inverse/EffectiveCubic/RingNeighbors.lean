import Statement.Inverse.EffectiveCubic.RingScan
import Theoretical.Inverse.Matching.MatchEdge

/-! # The finite candidate list tests exactly the ring edges and the added pairs -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic Finset

variable {n : ℕ} {M : Pairs n} {x y : Site n}

theorem siteAt_mark (x : Site n) : siteAt n (mark x) = x := by
  rcases x with i|j
  · simp [siteAt,mark,evenSite,Fin.ext_iff]
    omega
  have he : (2*j.val+1)/2 = j.val := by omega
  simp [siteAt,mark,oddSite,he]

theorem mem_ringNeighbors : y ∈ ringNeighbors x ↔ (ringGraph n).Adj x y := by
  simp only [ringNeighbors,mem_filter,mem_insert,mem_singleton]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases h with h|h
  · change mark x+1 = mark y ∨ mark y+1 = mark x at h
    rcases h with e|e
    · exact Or.inl (by rw [e,siteAt_mark])
    exact Or.inr (Or.inl (by rw [← e,Nat.add_sub_cancel,siteAt_mark]))
  rcases ((edge_adj ..).mp h).1 with ⟨_,e⟩|⟨_,e⟩
  · exact Or.inr (Or.inr (Or.inr e))
  exact Or.inr (Or.inr (Or.inl e))

theorem mem_contacts : y ∈ contacts M x ↔ (withPairs M).Adj x y := by
  simp only [contacts,mem_union,mem_ringNeighbors,mem_image,mem_filter,match_adj]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨e,⟨he,hx⟩,hy⟩|⟨e,⟨he,hx⟩,hy⟩)
    · exact ⟨e,he,Sym2.eq_iff.mpr (.inl ⟨hx,hy.symm⟩)⟩
    exact ⟨e,he,Sym2.eq_iff.mpr (.inr ⟨hx,hy.symm⟩)⟩
  rintro ⟨e,he,h⟩
  rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact Or.inl ⟨e,⟨he,hx⟩,hy.symm⟩
  exact Or.inr ⟨e,⟨he,hx⟩,hy.symm⟩

end BoundaryDomains.CodeGraph
