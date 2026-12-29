import Theoretical.Bounds.Preference.PivotChoice

/-! # Only the two tied labels give neighboring cells -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem side_choice (hu : ∀ i, Function.Injective (u i))
    {P : Label I T} (hp : cell u P) (hs : side P (Y,D)) :
    ∃ i, movable u Y D i ∧ choiceAt u Y D i P := by
  rcases hs with ⟨x,hx,rfl⟩|⟨i,hi,rfl⟩
  · change x ∉ Y at hx
    change cell u (insert x Y,D) at hp
    obtain ⟨i,hi,hl⟩ := hp.1 x
    refine ⟨i,⟨hi,?_⟩,hp,Or.inr ⟨x,hx,rfl,?_⟩⟩
    · intro y hy
      obtain ⟨j,hj,hj'⟩ := hp.1 y
      have hn : j ≠ i := by
        rintro rfl
        exact hx ((low_unique hu (mem_insert_self x Y) (mem_insert_of_mem hy) hl hj').symm ▸ hy)
      exact ⟨j,mem_erase.mpr ⟨hn,hj⟩,fun z hz => hj' z (mem_insert_of_mem hz)⟩
    rintro ⟨j,hj,hj'⟩
    have h' : low u (insert x Y) j x := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact le_rfl
      exact hj' z hz
    exact (mem_erase.mp hj).1 (no_tie hu hp (mem_erase.mp hj).2 hi (mem_insert_self _ _) h' hl)
  exact ⟨i,⟨hi,retain hp.1⟩,hp,Or.inl rfl⟩

theorem choice_side {P : Label I T} (hi : movable u Y D i)
    (hp : choiceAt u Y D i P) : cell u P ∧ side P (Y,D) := by
  refine ⟨hp.1,?_⟩
  rcases hp.2 with he|⟨x,hx,he,_⟩
  · exact Or.inr ⟨i,hi.1,he⟩
  exact Or.inl ⟨x,hx,he⟩

theorem two_neighbors [Fintype I] [Fintype T] (hu : ∀ i, Function.Injective (u i))
    (hd : dominant u Y D) (hs : D.card = Y.card+1) (hy : Y.Nonempty) :
    (univ.filter fun P : Label I T => cell u P ∧ side P (Y,D)).card = 2 := by
  obtain ⟨i,j,hne,he⟩ := two_moves hu hd hs hy
  have hi := (he i).mpr (Or.inl rfl)
  have hj := (he j).mpr (Or.inr rfl)
  obtain ⟨P,hp⟩ := pivot_exists hd hs hi
  obtain ⟨Q,hq⟩ := pivot_exists hd hs hj
  have hn : P ≠ Q := by
    rintro rfl
    exact hne (label_unique hd hi hp hq)
  refine card_eq_two.mpr ⟨P,Q,hn,?_⟩
  ext R
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨k,hk,hr⟩ := side_choice hu ha hb
    rcases (he k).mp hk with rfl|rfl
    · exact Or.inl (pivot_unique hu hr hp)
    exact Or.inr (pivot_unique hu hr hq)
  rintro (rfl|rfl)
  · exact choice_side hi hp
  exact choice_side hj hq

end BoundaryDomains.Bounds.Preference
