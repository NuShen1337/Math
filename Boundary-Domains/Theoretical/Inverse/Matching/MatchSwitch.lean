import Theoretical.Inverse.Matching.NewDistance

/-! # Replacing one matched pair by two pairs -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n} {i j u' v' : Fin n}

theorem unused_after_erase {e : Fin n × Fin n} {f : Fin n × Fin n → Fin n}
    (hf : Set.InjOn f (↑M : Set (Fin n × Fin n))) (he : e ∈ M) :
    f e ∉ (M.erase e).image f := by
  intro hh
  obtain ⟨a,ha,h⟩ := mem_image.mp hh
  exact (mem_erase.mp ha).1 (hf (mem_erase.mp ha).2 he h)

theorem Matching.larger (h : Matching r M) (hr : 3 ≤ r)
    (hi : i ∉ M.image Prod.fst) (hj : j ∉ M.image Prod.snd)
    (hh : left i ∉ near (withPairs M) (right j) (r+1)) :
    ∃ N : Pairs n, Matching r N ∧ M.card < N.card := by
  have he : (i,j) ∉ M := fun he => hi (mem_image.mpr ⟨_,he,rfl⟩)
  refine ⟨_,h.insert hr hi hj (fun p => (Nat.le_succ r).trans (far_first hh le_rfl p)),?_⟩
  rw [card_insert_of_notMem he]
  omega

theorem Matching.exchange (h : Matching r M) (hr : 3 ≤ r) (he : (i,j) ∈ M)
    (hu : u' ∉ M.image Prod.fst) (hv : v' ∉ M.image Prod.snd)
    (hx : left i ∉ near (withPairs M) (left u') (r+1))
    (hy : left i ∉ near (withPairs M) (right v') (r+1)) :
    ∃ N : Pairs n, Matching r N ∧ M.card < N.card := by
  have hf : u' ≠ i := fun eq => hu (mem_image.mpr ⟨_,he,eq.symm⟩)
  have hg : j ≠ v' := fun eq => hv (mem_image.mpr ⟨_,he,eq⟩)
  let R := M.erase (i,j)
  have hr' : R ⊆ M := erase_subset ..
  have ha : i ∉ R.image Prod.fst := unused_after_erase h.first he
  have hb : j ∉ R.image Prod.snd := unused_after_erase h.second he
  have hv' : v' ∉ R.image Prod.snd := fun hh => hv (image_mono _ hr' hh)
  have hu' : u' ∉ R.image Prod.fst := fun hh => hu (image_mono _ hr' hh)
  have h₁ : Matching r (Insert.insert (i,v') R) :=
    (h.erase _).insert hr ha hv'
      (fun p => (Nat.le_succ r).trans (far_first hy (pair_mono hr') p))
  have h₂ : u' ∉ (Insert.insert (i,v') R).image Prod.fst := by simp [hu',hf]
  have h₃ : j ∉ (Insert.insert (i,v') R).image Prod.snd := by simp [hb,hg]
  refine ⟨_,h₁.insert hr h₂ h₃
    (switch_distance h he (far_neighbor (pair_edge he) hx) (far_neighbor (pair_edge he) hy)),?_⟩
  have he₁ : (i,v') ∉ R := fun hh => ha (mem_image.mpr ⟨_,hh,rfl⟩)
  have he₂ : (u',j) ∉ Insert.insert (i,v') R := fun hh => h₂ (mem_image.mpr ⟨_,hh,rfl⟩)
  rw [card_insert_of_notMem he₂,card_insert_of_notMem he₁]
  have he₃ := card_erase_add_one he
  unfold R
  omega

end BoundaryDomains.Cubic
