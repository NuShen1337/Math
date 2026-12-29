import Theoretical.Bounds.Preference.SwapColor

/-! # A missing color has two incident faces when no cell is balanced -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem second_deletion (h : face u c a (X.erase x,C)) (hx : x ∈ X)
    (hy : y ∈ X) (hne : y ≠ x) (he : c y = c x) :
    (X.erase y).image c = C.erase a := by
  rw [← show (X.erase x).image c = C.erase a from h.2.2.2]
  ext i
  simp only [mem_image,mem_erase]
  constructor
  · rintro ⟨z,⟨_,hz⟩,rfl⟩
    by_cases hzx : z = x
    · subst z; exact ⟨y,⟨hne,hy⟩,he⟩
    exact ⟨z,⟨hzx,hz⟩,rfl⟩
  rintro ⟨z,⟨_,hz⟩,rfl⟩
  by_cases hzy : z = y
  · subst z; exact ⟨x,⟨hne.symm,hx⟩,he.symm⟩
  exact ⟨z,⟨hzy,hz⟩,rfl⟩

theorem either_face (hp : cell u (X,C)) (hn : X.image c ≠ C)
    (ha : a ∈ C) (hx : x ∈ X) (he : (X.erase x).image c = C.erase a) :
    ∃ Q R : Label I T, Q ≠ R ∧ ∀ P, face u c a P ∧ side (X,C) P ↔ P = Q ∨ P = R := by
  have hq := erase_face hp hx ha he
  have hx' : X.image c = insert (c x) (C.erase a) := by
    rw [← he,← image_insert,insert_erase hx]
  have hn' : c x ≠ a := by
    intro h
    rw [h,insert_erase ha] at hx'
    contradiction
  have hd : insert a (X.image c) = insert (c x) C := by
    rw [hx',insert_comm,insert_erase ha]
  by_cases h : c x ∈ C
  · have hyc : c x ∈ (X.erase x).image c := he.symm ▸ mem_erase.mpr ⟨hn',h⟩
    obtain ⟨y,hy,he'⟩ := mem_image.mp hyc
    obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
    have hr := erase_face hp hy' ha (second_deletion hq.1 hx hy' hyx he')
    refine ⟨(X.erase x,C),(X.erase y,C),?_,fun P => ⟨?_,fun h => h.elim (fun e => e.symm ▸ hq) (fun e => e.symm ▸ hr)⟩⟩
    · intro ht
      have hu : X.erase x = X.erase y := congrArg Prod.fst ht
      rw [hu] at hy
      exact notMem_erase _ _ hy
    rintro ⟨hf,hs⟩
    rcases side_kind hs with ⟨z,hz,rfl⟩|⟨j,hj,rfl⟩
    · by_cases hzx : z = x
      · subst z; exact Or.inl rfl
      by_cases hzy : z = y
      · subst z; exact Or.inr rfl
      exact (hyx (face_injective hf (mem_erase.mpr ⟨Ne.symm hzy,hy'⟩)
        (mem_erase.mpr ⟨Ne.symm hzx,hx⟩) he')).elim
    have hu := (face_labels hf).trans hd
    rw [insert_eq_of_mem h] at hu
    exact (hj (hu ▸ mem_insert_self j C)).elim
  have hr := add_face hp h ha hx'
  refine ⟨(X.erase x,C),(X,insert (c x) C),?_,fun P => ⟨?_,?_⟩⟩
  · intro ht
    have heq : X.erase x = X := congrArg Prod.fst ht
    exact notMem_erase _ _ (heq.symm ▸ hx)
  · rintro ⟨hf,hs⟩
    rcases side_kind hs with ⟨z,hz,rfl⟩|⟨j,hj,rfl⟩
    · by_cases hzx : z = x
      · subst z; exact Or.inl rfl
      have ht := mem_image_of_mem c (mem_erase.mpr ⟨Ne.symm hzx,hx⟩)
      rw [show (X.erase z).image c = C.erase a from hf.2.2.2] at ht
      exact (h (mem_erase.mp ht).2).elim
    exact Or.inr (Prod.ext rfl ((face_labels hf).trans hd))
  rintro (rfl|rfl)
  · exact hq
  exact hr

end BoundaryDomains.Bounds.Preference
