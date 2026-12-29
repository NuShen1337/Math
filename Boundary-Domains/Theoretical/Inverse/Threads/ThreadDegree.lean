import Theoretical.Inverse.Threads.ExternalLink
import Theoretical.Inverse.Port.RingDegree

/-! # Each site has at most one neighbor outside its path -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V]

theorem thread_degree (G : SimpleGraph V) (hr : 0 < r) (x : V × Site (span V r)) :
    (thread G (place r)).degree x ≤ 3 := by
  have : Nonempty V := ⟨x.1⟩
  have hn : 0 < span V r := Nat.mul_pos hr Fintype.card_pos
  let T := thread G (place r)
  let L := layers V (chain (span V r))
  let S := ((ringGraph (span V r)).neighborFinset x.2).image (Prod.mk x.1)
  have hs : S.card ≤ 2 :=
    card_image_le.trans (by rw [card_neighborFinset_eq_degree,ring_degree hn])
  have hi : ∀ y, L.Adj x y → y ∈ S := by
    intro y h
    exact mem_image.mpr ⟨y.2,(mem_neighborFinset _ _ _).mpr (Or.inl h.2),Prod.ext h.1 rfl⟩
  rw [← card_neighborFinset_eq_degree]
  by_cases h : ∀ y, T.Adj x y → L.Adj x y
  · exact (card_le_card (t:=S) (fun y hy => hi y (h y ((mem_neighborFinset _ _ _).mp hy)))).trans
      (hs.trans (by decide))
  push Not at h
  obtain ⟨y,e,f⟩ := h
  have ey := e.resolve_left f
  suffices T.neighborFinset x ⊆ insert y S from (card_le_card this).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right hs 1))
  intro z hz
  rcases (mem_neighborFinset _ _ _).mp hz with g|g
  · exact mem_insert_of_mem (hi _ g)
  have eq := place_injective hr (Sum.inl.inj (g.2.1.symm.trans ey.2.1))
  exact mem_insert.mpr (.inl (Prod.ext eq (g.2.2.trans ey.2.2.symm)))

end BoundaryDomains.Cubic
