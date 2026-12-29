import Theoretical.Inverse.Port.TubeIndex

/-! # The odd ring has two neighbors at every position -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem mark_surjective {s : ℕ} (h : s ≤ 2*n) : ∃ a : Site n, mark a = s := by
  by_cases he : s % 2 = 0
  · exact ⟨.inl ⟨s/2,by omega⟩,show 2*(s/2) = s by omega⟩
  exact ⟨.inr ⟨s/2,by omega⟩,show 2*(s/2)+1 = s by omega⟩

theorem ring_edge (hn : 0 < n) (x y : Site n) :
    (ringGraph n).Adj x y ↔ mark x+1 = mark y ∨ mark y+1 = mark x ∨
      mark x = 0 ∧ mark y = 2*n ∨ mark x = 2*n ∧ mark y = 0 := by
  rw [ringGraph,sup_adj,edge_adj]
  change (mark x+1 = mark y ∨ mark y+1 = mark x) ∨ _ ↔ _
  simp only [← (mark_injective n).eq_iff,ne_eq,evenSite,port,mark,Fin.val_last,Fin.val_zero]
  omega

theorem ring_two (hn : 0 < n) (x : Site n) :
    ∃ a b : Site n, a ≠ b ∧ ∀ y, (ringGraph n).Adj x y ↔ y = a ∨ y = b := by
  have hx := mark_le x
  obtain ⟨a,ha⟩ := mark_surjective (n:=n)
    (s := if mark x = 0 then 2*n else mark x-1) (by split <;> omega)
  obtain ⟨b,hb⟩ := mark_surjective (n:=n)
    (s := if mark x = 2*n then 0 else mark x+1) (by split <;> omega)
  refine ⟨a,b,?_,?_⟩
  · rw [ne_eq,← (mark_injective n).eq_iff]
    split_ifs at ha hb <;> omega
  intro y
  rw [ring_edge hn]
  have h₁ : y = a ↔ mark y = mark a := (mark_injective n).eq_iff.symm
  have h₂ : y = b ↔ mark y = mark b := (mark_injective n).eq_iff.symm
  rw [h₁,h₂]
  have hy := mark_le y
  split_ifs at ha hb <;> omega

theorem ring_degree (hn : 0 < n) (x : Site n) : (ringGraph n).degree x = 2 := by
  obtain ⟨a,b,he,hh⟩ := ring_two hn x
  have he' : (ringGraph n).neighborFinset x = {a,b} := by
    ext y
    rw [mem_neighborFinset,hh,mem_insert,mem_singleton]
  rw [← card_neighborFinset_eq_degree,he']
  simp [he]

end BoundaryDomains.Cubic
