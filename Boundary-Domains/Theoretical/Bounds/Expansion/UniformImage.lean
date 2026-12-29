import Statement.Bounds.Sparse.ExpanderData

/-! # The image of a fixed subset under a uniform permutation -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem same_size {U V : Finset ι} (h : U.card = V.card) :
    ∃ σ : Perm ι, U.image σ = V := by
  let e := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact image_subset_iff.mpr fun x hx => e.extendSubtype_mem _ hx
  · rw [card_image_of_injective _ e.extendSubtype.injective,h]

theorem equal_fibers (U : Finset ι) {V W : Finset ι} (h : V.card = W.card) :
    (univ.filter (fun σ : Perm ι => U.image σ = V)).card =
    (univ.filter (fun σ : Perm ι => U.image σ = W)).card := by
  obtain ⟨e,he⟩ := same_size h
  refine card_bij' (fun σ _ => σ.trans e) (fun σ _ => σ.trans e.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change U.image (e ∘ σ) = W
    rw [← image_image,(mem_filter.mp hσ).2,he]
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change U.image (e.symm ∘ σ) = V
    rw [← image_image,(mem_filter.mp hσ).2,← he,image_image]
    simp
  · intro σ _
    ext x
    simp
  · intro σ _
    ext x
    simp

theorem contained_count (U W : Finset ι) :
    (contained U W).card = W.card.choose U.card *
      (univ.filter (fun σ : Perm ι => U.image σ = U)).card := by
  have h (σ : Perm ι) : U.image σ ∈ W.powersetCard U.card ↔ U.image σ ⊆ W := by
    rw [mem_powersetCard,card_image_of_injective _ σ.injective,eq_self,and_true]
  have he := sum_card_fiberwise_eq_card_filter univ (W.powersetCard U.card)
    (fun σ : Perm ι => U.image σ)
  simp_rw [h] at he
  unfold contained
  rw [← he,← card_powersetCard,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun V hV => equal_fibers U (mem_powersetCard.mp hV).2

theorem contained_prob (U W : Finset ι) :
    ((contained U W).card : ℝ) =
      (Fintype.card (Perm ι) : ℝ) * (W.card.choose U.card / ((Fintype.card ι).choose U.card : ℝ)) := by
  have hc : 0 < ((Fintype.card ι).choose U.card : ℝ) := by
    exact_mod_cast Nat.choose_pos U.card_le_univ
  have he := contained_count U univ
  have hu : contained U univ = univ := by ext; simp [contained]
  rw [hu,card_univ,card_univ] at he
  rw [contained_count,he]
  push_cast
  field_simp

theorem trapped_count (U W : Finset ι) :
    ((trapped U W).card : ℝ) = (Fintype.card (Draw ι) : ℝ) *
      ((W.card.choose U.card:ℝ) / (Fintype.card ι).choose U.card)^10 := by
  simp only [trapped,Fintype.card_piFinset_const,Draw,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,contained_prob,mul_pow]

end BoundaryDomains.Bounds.Expanders
