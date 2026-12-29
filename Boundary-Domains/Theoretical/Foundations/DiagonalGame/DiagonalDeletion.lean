import Statement.Foundations.DiagonalGame.DiagonalSlots

/-! # Removing one endpoint of each ordered conflict -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {A B : Fin N → Option V}

theorem label_exists (i : ↥(retained G A B)) :
    ∃ v, A i.val = some v ∧ B i.val = some v := by
  simpa [active] using (mem_sdiff.mp i.property).1

theorem surviving_answers (i j : ↥(retained G A B)) (hne : i ≠ j) {u v : V}
    (hu : A i.val = some u) (hv : B j.val = some v) : u ≠ v ∧ ¬ G.Adj u v := by
  apply not_or.mp
  intro hc
  have hp : (i.val,j.val) ∈ losses G A B :=
    mem_filter.mpr ⟨mem_univ _,fun he => hne (Subtype.ext he),u,v,hu,hv,hc⟩
  exact (mem_sdiff.mp i.property).2 (mem_image_of_mem Prod.fst hp)

theorem retained_bound [Fintype V] (G : SimpleGraph V) (A B : Fin N → Option V) :
    (retained G A B).card ≤ G.indepNum := by
  choose f hf using (fun i : ↥(retained G A B) => label_exists i)
  have good (i j : ↥(retained G A B)) (hne : i ≠ j) :=
    surviving_answers i j hne (hf i).1 (hf j).2
  have hi : Function.Injective f := fun i j he => by
    by_contra hn
    exact (good i j hn).1 he
  have hs : G.IsIndepSet (univ.image f) := by
    intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (good i j (fun h => hne (congrArg f h))).2
  have ht := hs.card_le_indepNum
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at ht
  exact ht

theorem active_bound [Fintype V] (G : SimpleGraph V) (A B : Fin N → Option V) :
    (active A B).card ≤ min N G.indepNum + (losses G A B).card := by
  have hx := card_le_card_sdiff_add_card (s := active A B) (t := (losses G A B).image Prod.fst)
  have h₁ := retained_bound G A B
  have h₂ : (retained G A B).card ≤ N := by
    simpa using card_le_univ (retained G A B)
  exact hx.trans (Nat.add_le_add (le_min h₂ h₁) card_image_le)

end BoundaryDomains.Diagonal
