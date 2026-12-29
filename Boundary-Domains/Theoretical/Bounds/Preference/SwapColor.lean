import Theoretical.Bounds.Preference.Dominating

/-! # The two ways to obtain a colored face -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem face_injective (h : face u c a (Y,D)) : Set.InjOn c ↑Y := by
  obtain ⟨_,hc,ha,he⟩ := h
  change Y.image c = D.erase a at he
  change D.card = Y.card+1 at hc
  rw [← card_image_iff,he]
  have := card_erase_add_one (show a ∈ D from ha)
  omega

theorem face_labels (h : face u c a (Y,D)) : D = insert a (Y.image c) := by
  rw [show Y.image c = D.erase a from h.2.2.2,insert_erase (show a ∈ D from h.2.2.1)]

theorem erase_color (h : Set.InjOn c ↑X) (hx : x ∈ X) :
    (X.erase x).image c = (X.image c).erase (c x) := by
  refine Subset.antisymm ?_ (erase_image_subset_image_erase c X x)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨fun e => hne (h hz hx e),mem_image_of_mem c hz⟩

theorem side_kind {Q : Label I T} (hs : side (X,C) Q) :
    (∃ x ∈ X, Q = (X.erase x,C)) ∨ (∃ i ∉ C, Q = (X,insert i C)) := by
  obtain ⟨Y,D⟩ := Q
  simp only [side,Prod.mk.injEq] at hs
  rcases hs with ⟨x,hx,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
  · exact Or.inl ⟨x,mem_insert_self _ _,by rw [erase_insert hx]⟩
  exact Or.inr ⟨i,notMem_erase _ _,by rw [insert_erase hi]⟩

theorem erase_face (hp : cell u (X,C)) (hx : x ∈ X) (ha : a ∈ C)
    (he : (X.erase x).image c = C.erase a) :
    face u c a (X.erase x,C) ∧ side (X,C) (X.erase x,C) := by
  refine ⟨⟨?_,?_,ha,he⟩,Or.inl ⟨x,notMem_erase _ _,by simp [insert_erase hx]⟩⟩
  · intro y
    obtain ⟨i,hi,hl⟩ := hp.1 y
    exact ⟨i,hi,fun z hz => hl z (mem_erase.mp hz).2⟩
  exact (show C.card = X.card from hp.2).trans (card_erase_add_one hx).symm

theorem add_face (hp : cell u (X,C)) (hj : j ∉ C) (ha : a ∈ C)
    (he : X.image c = insert j (C.erase a)) :
    face u c a (X,insert j C) ∧ side (X,C) (X,insert j C) := by
  refine ⟨⟨?_,?_,mem_insert_of_mem ha,?_⟩,
    Or.inr ⟨j,mem_insert_self _ _,by simp [erase_insert hj]⟩⟩
  · intro y
    obtain ⟨i,hi,hl⟩ := hp.1 y
    exact ⟨i,mem_insert_of_mem hi,hl⟩
  · change (insert j C).card = X.card+1
    rw [card_insert_of_notMem hj,show C.card = X.card from hp.2]
  change X.image c = (insert j C).erase a
  rw [erase_insert_of_ne (show j ≠ a by rintro rfl; contradiction),he]

theorem has_deletion (hn : X.image c ≠ C) {Q : Label I T}
    (hf : face u c a Q) (hs : side (X,C) Q) :
    a ∈ C ∧ ∃ x ∈ X, (X.erase x).image c = C.erase a := by
  rcases side_kind hs with ⟨x,hx,rfl⟩|⟨j,hj,rfl⟩
  · exact ⟨hf.2.2.1,x,hx,hf.2.2.2⟩
  have he : X.image c = (insert j C).erase a := hf.2.2.2
  have hne : a ≠ j := by
    rintro rfl
    rw [erase_insert hj] at he
    exact hn he
  have ha : a ∈ C := (mem_insert.mp hf.2.2.1).resolve_left hne
  rw [erase_insert_of_ne hne.symm] at he
  obtain ⟨x,hx,he'⟩ := mem_image.mp (show j ∈ X.image c by rw [he]; exact mem_insert_self _ _)
  refine ⟨ha,x,hx,?_⟩
  rw [erase_color (face_injective hf) hx,he,he',
    erase_insert (show j ∉ C.erase a from fun z => hj (mem_erase.mp z).2)]

end BoundaryDomains.Bounds.Preference
