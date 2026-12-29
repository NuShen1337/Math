import Theoretical.Bounds.Preference.TwoPivots

/-! # Each removable label chooses exactly one neighboring cell -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem blocked_by (h : dominant u Y D) (hn : ¬∃ j ∈ D.erase i, low u Y j x) :
    i ∈ D ∧ low u Y i x := by
  obtain ⟨j,hj,hx⟩ := h x
  by_cases he : j = i
  · subst j; exact ⟨hj,hx⟩
  exact (hn ⟨j,mem_erase.mpr ⟨he,hj⟩,hx⟩).elim

theorem chosen_max (h : dominant u (insert x Y) D)
    (hy : ¬∃ j ∈ D.erase i, low u Y j y) : u i y ≤ u i x := by
  obtain ⟨j,hj,hl⟩ := h y
  by_cases he : j = i
  · subst j; exact hl x (mem_insert_self _ _)
  exact (hy ⟨j,mem_erase.mpr ⟨he,hj⟩,fun z hz => hl z (mem_insert_of_mem hz)⟩).elim

theorem pivot_exists [Fintype T] (h : dominant u Y D) (hc : D.card = Y.card+1)
    (hi : movable u Y D i) : ∃ P, choiceAt u Y D i P := by
  by_cases hd : dominant u Y (D.erase i)
  · have := card_erase_add_one hi.1
    exact ⟨(Y,D.erase i),⟨hd,show (D.erase i).card = Y.card by omega⟩,Or.inl rfl⟩
  let U := univ.filter fun y => ¬∃ j ∈ D.erase i, low u Y j y
  obtain ⟨z,hz⟩ := not_forall.mp hd
  obtain ⟨x,hx,hm⟩ := U.exists_max_image (u i) ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have hx' := (mem_filter.mp hx).2
  have hxy : x ∉ Y := fun hn => hx' (hi.2 x hn)
  refine ⟨(insert x Y,D),⟨?_,show D.card = (insert x Y).card by rw [card_insert_of_notMem hxy,hc]⟩,
    Or.inr ⟨x,hxy,rfl,hx'⟩⟩
  intro y
  by_cases hy : ∃ j ∈ D.erase i, low u Y j y
  · obtain ⟨j,hj,hl⟩ := hy
    refine ⟨j,(mem_erase.mp hj).2,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · by_contra! hn
      exact hx' ⟨j,hj,fun z hz => hn.le.trans (hl z hz)⟩
    exact hl t ht
  refine ⟨i,hi.1,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact hm y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  exact (blocked_by h hy).2 t ht

theorem pivot_unique (hu : ∀ i, Function.Injective (u i)) {P Q : Label I T}
    (hp : choiceAt u Y D i P) (hq : choiceAt u Y D i Q) : P = Q := by
  rcases hp with ⟨hp,rfl|⟨x,hx,rfl,hw⟩⟩ <;>
    rcases hq with ⟨hq,rfl|⟨y,hy,rfl,hv⟩⟩
  · rfl
  · exact (hv (hp.1 y)).elim
  · exact (hw (hq.1 x)).elim
  have he := hu i (le_antisymm (chosen_max (y:=x) (x:=y) hq.1 hw)
    (chosen_max (y:=y) (x:=x) hp.1 hv))
  rw [he]

theorem label_unique {P : Label I T} (h : dominant u Y D)
    (hi : movable u Y D i)
    (hp : choiceAt u Y D i P) (hq : choiceAt u Y D j P) : i = j := by
  rcases hp.2 with rfl|⟨x,hx,rfl,hw⟩ <;>
    rcases hq.2 with he|⟨y,hy,he,hv⟩ <;> simp only [Prod.mk.injEq] at he
  · by_contra hn
    have hk := mem_erase.mpr ⟨hn,hi.1⟩
    rw [← he.2] at hk
    exact notMem_erase _ _ hk
  · exact (hy (he.1.symm ▸ mem_insert_self y Y)).elim
  · exact (hx (he.1 ▸ mem_insert_self x Y)).elim
  have hxy : x = y := (mem_insert.mp (show x ∈ insert y Y by rw [← he.1]; exact mem_insert_self _ _)).resolve_right hx
  subst y
  by_contra hn
  exact hv ⟨i,mem_erase.mpr ⟨hn,hi.1⟩,(blocked_by h hw).2⟩

end BoundaryDomains.Bounds.Preference
