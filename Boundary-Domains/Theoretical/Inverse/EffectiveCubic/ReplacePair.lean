import Theoretical.Inverse.EffectiveCubic.ChosenPair

/-! # The chosen exchange adds exactly one pair and preserves girth -/

namespace BoundaryDomains.CodeGraph

open Cubic Finset

variable {n r : ℕ} {M : Pairs n} {i j u v : Fin n}

theorem exchange_at (h : Matching r M) (hr : 3 ≤ r) (he : (i,j) ∈ M)
    (hu : u ∉ M.image Prod.fst) (hv : v ∉ M.image Prod.snd)
    (hx : left i ∉ near (withPairs M) (left u) (r+1))
    (hy : left i ∉ near (withPairs M) (right v) (r+1)) :
    Matching r (insert (u,j) (insert (i,v) (M.erase (i,j)))) ∧
      (insert (u,j) (insert (i,v) (M.erase (i,j)))).card = M.card + 1 := by
  have hf : u ≠ i := fun eq => hu (mem_image.mpr ⟨_,he,eq.symm⟩)
  have hg : j ≠ v := fun eq => hv (mem_image.mpr ⟨_,he,eq⟩)
  let R := M.erase (i,j)
  have hi : R ⊆ M := erase_subset ..
  have ha : i ∉ R.image Prod.fst := unused_after_erase h.first he
  have hb : j ∉ R.image Prod.snd := unused_after_erase h.second he
  have hv' : v ∉ R.image Prod.snd := fun hv' => hv (image_mono _ hi hv')
  have hu' : u ∉ R.image Prod.fst := fun hu' => hu (image_mono _ hi hu')
  have h₁ := (h.erase (i,j)).insert hr ha hv'
    (fun p => (Nat.le_succ r).trans (far_first hy (pair_mono hi) p))
  have h₂ : u ∉ (insert (i,v) R).image Prod.fst := by simp [hu',hf]
  have h₃ : j ∉ (insert (i,v) R).image Prod.snd := by simp [hb,hg]
  refine ⟨h₁.insert hr h₂ h₃
    (switch_distance h he (far_neighbor (pair_edge he) hx) (far_neighbor (pair_edge he) hy)),?_⟩
  have h₄ : (i,v) ∉ R := fun h₄ => ha (mem_image.mpr ⟨_,h₄,rfl⟩)
  have h₅ : (u,j) ∉ insert (i,v) R := fun h₅ => h₂ (mem_image.mpr ⟨_,h₅,rfl⟩)
  rw [card_insert_of_notMem h₅,card_insert_of_notMem h₄,card_erase_add_one he]

theorem extendAt_spec (hn : 0 < n) (h : Matching r M) (hr : 3 ≤ r)
    (hu : u ∉ M.image Prod.fst) (hv : v ∉ M.image Prod.snd)
    (hx : left i ∉ near (withPairs M) (left u) (r+1))
    (hy : left i ∉ near (withPairs M) (right v) (r+1)) :
    Matching r (extendAt hn M i u v) ∧ (extendAt hn M i u v).card = M.card + 1 := by
  unfold extendAt
  split
  · exact exchange_at h hr (first_mate hn ‹_›) hu hv hx hy
  rename_i hi
  have he : (i,v) ∉ M := fun he => hi (mem_image.mpr ⟨_,he,rfl⟩)
  exact ⟨h.insert hr hi hv (fun p => (Nat.le_succ r).trans (far_first hy le_rfl p)),
    card_insert_of_notMem he⟩

end BoundaryDomains.CodeGraph
