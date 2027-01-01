import Paper.SpecifiedGraphs

/-! First-rank and first-dimension bounds for the two fifteen-axis examples and their two disjoint unions. -/

noncomputable section
namespace Fifteen

open PackingToRank Module Submodule

theorem padding_rank (q m : ℕ) : packingRank (padding q) m = q*m := by
  apply le_antisymm
  · obtain ⟨U,hu,hr⟩ := (le_packingRank_iff (G := padding q) (d := m)).mp (le_refl _)
    have hb (i : Fin q) : ∑ j, finrank ℂ (U (i,j)) ≤ m := by
      have hp : Pairwise (fun j k => U (i,j) ⟂ U (i,k)) := fun {_ _} h => hu ⟨rfl,h⟩
      rw [← dim_iSup_ortho hp]
      exact (Submodule.finrank_le _).trans_eq (dim_space m)
    rw [Fintype.sum_prod_type] at hr
    exact hr.trans ((Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp))
  · let Y (x : Fin q × Axis) : Submodule ℂ (Space m) := if x.2 = 0 then ⊤ else ⊥
    have hy : IsPacking (padding q) Y := by
      intro x y h
      by_cases hx : x.2 = 0
      · have hy : y.2 ≠ 0 := fun e => h.2 (hx.trans e.symm)
        simp [Y,hy]
      · simp [Y,hx]
    apply le_packingRank_iff.mpr
    refine ⟨Y,hy,?_⟩
    rw [Fintype.sum_prod_type]
    have he (i : Fin q) : ∑ j, finrank ℂ (Y (i,j)) = m := by
      rw [Finset.sum_eq_single 0]
      · change finrank ℂ ↥(⊤ : Submodule ℂ (Space m)) = m
        simp
      · intro j _ hj
        rw [show Y (i,j) = ⊥ from ite_eq_right hj, finrank_bot]
      · simp
    simp [he]

theorem padding_number (q : ℕ) : packingNumber (padding q) = q := by
  apply le_antisymm
  · apply packingNumber_le
    intro m hm
    rw [padding_rank,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  · simpa [padding_rank] using packingRatio_le (padding q) Nat.one_pos

theorem bounds_G :
    BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
      (↑(Fintype.card (Vertex seven B) ^ 2 + 1 : ℕ) * 840) := by
  simpa only [Nat.cast_ofNat,show (56 : ℝ)*15 = 840 by norm_num] using
    quadratic_scale_at G 15 (by decide) _ number_G exact_G

theorem bounds_C :
    BudgetBounds (transfer C) id (packingNumber C)⁻¹
      (↑(Fintype.card (Vertex twist B) ^ 2 + 1 : ℕ) * 60) := by
  rw [show (60 : ℝ) = 4*(↑(15:ℕ) : ℝ) by norm_num]
  apply reciprocal_scale_at C 15 (by decide)
  · intro m hm
    rw [number_C,le_sub_iff_add_le']
    exact_mod_cast bound_C hm
  · intro d hd
    have h : (packingRank C (15*d) : ℝ) + 15 = 15 * ((Q twist B : ℝ)*d) := by
      exact_mod_cast exact_C hd
    rw [number_C]
    push_cast
    linarith

set_option synthInstance.maxSize 768

theorem same_size : Fintype.card V₀ = Fintype.card V₁ := by
  have hc : Fintype.card (Fin (Q twist B) × Axis) = Fintype.card (Vertex twist B) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,vertex_card,mul_comm]
  exact Fintype.card_sum.trans ((congrArg (Fintype.card (Vertex seven B) + ·) hc).trans
    Fintype.card_sum.symm)

theorem fast_number : packingNumber (G ⊕g padding (Q twist B)) =
    (↑(Q seven B + Q twist B : ℕ) : ℝ) - lambda := by
  rw [packingNumber_union,number_G,padding_number,Nat.cast_add]
  ring

theorem fast_profile (d : ℕ) :
    packingRank (G ⊕g padding (Q twist B)) (15*d) + 15*⌈lambda*d⌉₊ =
      15*((Q seven B + Q twist B)*d) := by
  rw [packingRank_union,padding_rank,add_right_comm,exact_G]
  ring

theorem different_budgets :
    Fintype.card (PackingToRank.Vertex V₀) = Fintype.card (PackingToRank.Vertex V₁) ∧
    xiF H₀ = xiF H₁ ∧ Irrational (xiF H₀) ∧
    BudgetScale H₀ Real.sqrt ∧ BudgetScale H₁ id := by
  unfold H₀ H₁
  refine ⟨?_,?_,?_,⟨_,_,quadratic_scale_at _ 15 (by decide) _ fast_number fast_profile⟩,?_⟩
  · rw [transfer_card,transfer_card,same_size]
  · rw [xiF_transfer,xiF_transfer,packingNumber_union,packingNumber_union,padding_number,number_C]
    rw [show Fintype.card V₀ = Fintype.card V₁ from same_size]
  · rw [irrational_transfer_iff,fast_number]
    exact lambda_irrational.natCast_sub _
  · refine ⟨_,_,reciprocal_scale_at (G ⊕g C) 15 (by decide) ?_ ?_⟩
    · intro m hm
      have h₁ := (div_le_iff₀ (by positivity)).mp (packingRatio_le G hm)
      have h₂ : (packingRank C m : ℝ) + 1 ≤ (Q twist B : ℝ)*m := by exact_mod_cast bound_C hm
      rw [packingNumber_union,packingRank_union,number_C,Nat.cast_add]
      linarith
    · intro d hd
      have h₁ : (packingRank G (15*d) : ℝ) + 15*⌈lambda*d⌉₊ = 15*((Q seven B : ℝ)*d) := by
        exact_mod_cast exact_G d
      have h₂ : (packingRank C (15*d) : ℝ) + 15 = 15*((Q twist B : ℝ)*d) := by
        exact_mod_cast exact_C hd
      have h₃ := Nat.ceil_lt_add_one (mul_nonneg (by linarith [lambda_interval.1] : 0 ≤ lambda)
        (Nat.cast_nonneg d))
      rw [packingNumber_union,packingRank_union,number_G,number_C]
      push_cast
      linarith

end Fifteen
end
