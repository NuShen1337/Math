import Statement.Bounds.FixedPoint.PreferenceData

/-! # A tied minimum survives deletion of either of its labels -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem low_unique (hu : ∀ i, Function.Injective (u i))
    (hx : x ∈ X) (hy : y ∈ X) (p : low u X i x) (q : low u X i y) : x = y := by
  exact hu i (le_antisymm (p y hy) (q x hx))

theorem retain (h : dominant u X C) : retained u X C := by
  exact fun x _ => h x

theorem tied (hu : ∀ i, Function.Injective (u i)) (h : retained u X C)
    (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) (hx : x ∈ X)
    (p : low u X i x) (q : low u X j x) : movable u X C i := by
  refine ⟨hi,?_⟩
  intro z hz
  obtain ⟨r,hr,hs⟩ := h z hz
  by_cases e : r = i
  · subst r
    rw [low_unique hu hz hx hs p]
    exact ⟨j,mem_erase.mpr ⟨hne.symm,hj⟩,q⟩
  exact ⟨r,mem_erase.mpr ⟨e,hr⟩,hs⟩

theorem size_condition (hu : ∀ i, Function.Injective (u i)) (h : retained u X C) :
    X.card ≤ C.card := by
  choose f hf hp using h
  simpa only [card_univ,Fintype.card_coe] using card_le_card_of_injOn (fun x : X => f x.val x.property)
    (s:=univ) (t:=C) (fun x _ => hf _ _) (fun x _ y _ he =>
      Subtype.ext (low_unique hu x.property y.property (hp _ _) (by dsimp only at he; rw [he]; exact hp _ _)))


theorem no_tie (hu : ∀ i, Function.Injective (u i)) (h : cell u (X,C))
    (hi : i ∈ C) (hj : j ∈ C) (hx : x ∈ X)
    (p : low u X i x) (q : low u X j x) : i = j := by
  by_contra hne
  have hb := size_condition hu (tied hu (retain h.1) hi hj hne hx p q).2
  change X.card ≤ (C.erase i).card at hb
  have hd : C.card = X.card := h.2
  have := card_erase_add_one hi
  omega

theorem image_low (hu : ∀ i, Function.Injective (u i)) (h : retained u X C)
    {f : I → T} (hf : ∀ i, f i ∈ X ∧ low u X i (f i)) : C.image f = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hf i).1
  intro hx
  obtain ⟨i,hi,hh⟩ := h x hx
  exact mem_image.mpr ⟨i,hi,low_unique hu (hf i).1 hx (hf i).2 hh⟩

end BoundaryDomains.Bounds.Preference
