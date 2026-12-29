import Statement.Bounds.Sparse.ExpanderData

/-! # Degree and cut size after suppressing loops and repeated edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {α : Type} [Fintype α] [LinearOrder α] {π : Draw α}

theorem link_degree (π : Draw α) (v : α) :
    (∑ e ∈ links π, (mark {e.1} v + mark {e.2} v)) ≤ 20 := by
  let f : α × α → ℝ := fun e => mark {e.1} v + mark {e.2} v
  let g : Fin 10 × α → α × α := fun p => (min p.2 (π p.1 p.2),max p.2 (π p.1 p.2))
  have hf (e) : 0 ≤ f e := by
    unfold f mark
    split_ifs <;> norm_num
  have hg (x y) : f (min x y, max x y) = mark {x} v + mark {y} v := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  have hm : (∑ x : α, mark {x} v) = 1 := by simp [mark]
  have hj (j : Fin 10) : (∑ x : α, f (g (j,x))) = 2 := by
    have he := Equiv.sum_comp (π j) (fun x => mark {x} v)
    unfold g
    simp only [hg,sum_add_distrib,he,hm]
    norm_num
  have hs : links π ⊆ univ.image g := filter_subset _ _
  calc
    _ ≤ ∑ e ∈ univ.image g, f e :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)
    _ ≤ ∑ x, f (g x) := sum_image_le_of_nonneg fun _ _ => hf _
    _ = _ := by rw [Fintype.sum_prod_type]; simp [hj]; norm_num

theorem link_cut (π : Draw α) (U : Finset α) :
    ((outside π U).card:ℝ) ≤ ∑ e ∈ links π, |mark U e.1 - mark U e.2| := by
  let S := (links π).filter (fun e => ¬(e.1 ∈ U ↔ e.2 ∈ U))
  let f : α × α → α := fun e => if e.1 ∈ U then e.2 else e.1
  have hs : outside π U ⊆ S.image f := by
    intro v hv
    obtain ⟨hm,hv⟩ := mem_sdiff.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    let w := π j u
    have hw : w ∉ U := hv
    have hn : u ≠ w := by intro h; exact hw (h ▸ hu)
    have he : (min u w,max u w) ∈ links π := by
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(j,u),mem_univ _,rfl⟩,?_⟩
      rcases hn.lt_or_gt with h|h
      · simpa [min_eq_left h.le,max_eq_right h.le] using h
      · simpa [min_eq_right h.le,max_eq_left h.le] using h
    refine mem_image.mpr ⟨(min u w,max u w),mem_filter.mpr ⟨he,?_⟩,?_⟩
    · rcases le_total u w with h|h
      · simp [min_eq_left h,max_eq_right h,hu,hw]
      · simp [min_eq_right h,max_eq_left h,hu,hw]
    · change f (min u w,max u w) = w
      rcases le_total u w with h|h
      · simp [f,min_eq_left h,max_eq_right h,hu]
      · simp [f,min_eq_right h,max_eq_left h,hw]
  have hv (e : α × α) : |mark U e.1 - mark U e.2| =
      if ¬(e.1 ∈ U ↔ e.2 ∈ U) then 1 else 0 := by
    by_cases h : e.1 ∈ U <;> by_cases g : e.2 ∈ U <;> simp [mark,h,g]
  simp_rw [hv]
  rw [sum_boole]
  exact_mod_cast ((card_le_card hs).trans card_image_le)

end BoundaryDomains.Bounds.Expanders
