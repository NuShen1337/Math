import Statement.Foundations.DiagonalGame.DiagonalSlots

/-! # Partitioning all ordered questions into wins and losses -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {A B : Fin N → Option V}

theorem ordered_pairs (G : SimpleGraph V) (A B : Fin N → Option V) :
    (winners G A B).card + (losses G A B).card + N = N^2 + (active A B).card := by
  let δ : Fin N → Fin N × Fin N := fun i => (i,i)
  have hδ : Function.Injective δ := fun _ _ h => congrArg Prod.fst h
  let T : Finset (Fin N × Fin N) := univ \ univ.image δ
  have ht : T.card + N = N^2 := by
    have hx := card_sdiff_add_card_eq_card (subset_univ (univ.image δ))
    rw [card_image_of_injective _ hδ,card_univ,card_univ,Fintype.card_prod,
      Fintype.card_fin,← sq] at hx
    exact hx
  have hd (i j : Fin N) : (i,j) ∈ T ↔ i ≠ j := by simp [T,δ]
  have hl : losses G A B ⊆ T := by
    rintro ⟨i,j⟩ h
    exact (hd i j).mpr (mem_filter.mp h).2.1
  have hs : Disjoint ((active A B).image δ) (T \ losses G A B) := by
    apply disjoint_left.mpr
    intro ij hm hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact (hd i i).mp (mem_sdiff.mp hn).1 rfl
  have he : winners G A B = (active A B).image δ ∪ (T \ losses G A B) := by
    ext ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simp [winners,T,δ]
    · simp [winners,T,δ,h,Ne.symm h]
  rw [he,card_union_of_disjoint hs,card_image_of_injective _ hδ]
  have hf := card_sdiff_add_card_eq_card hl
  omega

theorem score_formula (G : SimpleGraph V) (A B : Fin N → Option V) (hn : 0 < N) :
    probability G A B =
      1 - 1/(N:ℝ) + ((active A B).card - ((losses G A B).card:ℝ))/(N:ℝ)^2 := by
  have he : ((winners G A B).card:ℝ) + (losses G A B).card + N =
      (N:ℝ)^2 + (active A B).card := by exact_mod_cast ordered_pairs G A B
  rw [probability]
  field_simp
  linarith

end BoundaryDomains.Diagonal
