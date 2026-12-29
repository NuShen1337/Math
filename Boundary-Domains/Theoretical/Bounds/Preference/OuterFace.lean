import Theoretical.Bounds.Preference.PivotCount
import Theoretical.Bounds.Preference.ColorRows

/-! # The exceptional face is supported on the empty set -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem zero_face (u : I → T → L) (c : T → I) (a : I) : face u c a (∅,{a}) := by
  refine ⟨fun x => ⟨a,mem_singleton_self _,fun y hy => (notMem_empty y hy).elim⟩,
    by simp,mem_singleton_self _,by simp⟩

theorem empty_faces (h : face u c a (Y,D)) (hy : ¬Y.Nonempty) :
    (Y,D) = (∅,{a}) := by
  have he := face_labels h
  simp [he,not_nonempty_iff_eq_empty.mp hy]

theorem outer_neighbor [Fintype T] [Nonempty T] [Fintype I]
    (u : I → T → L) (a : I) (hu : ∀ i, Function.Injective (u i)) :
    (univ.filter fun P : Label I T => cell u P ∧ side P (∅,{a})).card = 1 := by
  obtain ⟨x,_,hx⟩ := univ.exists_max_image (u a) univ_nonempty
  refine card_eq_one.mpr ⟨({x},{a}),?_⟩
  ext P
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨hp,⟨y,_,rfl⟩|⟨i,hi,rfl⟩⟩
    · obtain ⟨j,hj,hj'⟩ := hp.1 x
      have hja : j = a := mem_singleton.mp hj
      subst j
      have he := hu a (le_antisymm (hj' y (mem_insert_self _ _)) (hx _ (mem_univ y)))
      simp [he]
    obtain ⟨j,hj,_⟩ := hp.1 x
    have hia : i = a := mem_singleton.mp hi
    simp [hia] at hj
  rintro rfl
  refine ⟨⟨fun y => ⟨a,mem_singleton_self _,?_⟩,by simp⟩,
    Or.inl ⟨x,notMem_empty _,rfl⟩⟩
  intro z hz
  rw [mem_singleton.mp hz]
  exact hx _ (mem_univ y)

end BoundaryDomains.Bounds.Preference
