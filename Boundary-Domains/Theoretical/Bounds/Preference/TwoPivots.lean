import Theoretical.Bounds.Preference.Dominating

/-! # Exactly two removable labels of a nonempty dominant face -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem two_moves (hu : ∀ i, Function.Injective (u i)) (h : dominant u X C)
    (hc : C.card = X.card+1) (hx : X.Nonempty) :
    ∃ i j, i ≠ j ∧ ∀ k, movable u X C k ↔ k = i ∨ k = j := by
  have ht (i : I) : ∃ x ∈ X, low u X i x := X.exists_min_image (u i) hx
  choose f hf hp using ht
  have hh (i : I) := And.intro (hf i) (hp i)
  have him := image_low hu (retain h) hh
  have hn : ¬ Set.InjOn f ↑C := by
    intro he
    have := card_image_iff.mpr he
    rw [him] at this
    omega
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨i,hi,j,hj,he,hne⟩ := hn
  have pi := hp i
  have pj : low u X j (f i) := he.symm ▸ hp j
  refine ⟨i,j,hne,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨hk,hk'⟩
    by_contra! ho
    have hf' := image_low hu hk' hh
    have inj : Set.InjOn f ↑(C.erase k) := by
      rw [← card_image_iff,hf']
      have := card_erase_add_one hk
      omega
    exact hne (inj (mem_erase.mpr ⟨ho.1.symm,hi⟩) (mem_erase.mpr ⟨ho.2.symm,hj⟩) he)
  rintro (rfl|rfl)
  · exact tied hu (retain h) hi hj hne (hf _) pi pj
  exact tied hu (retain h) hj hi hne.symm (hf _) pj pi

end BoundaryDomains.Bounds.Preference
