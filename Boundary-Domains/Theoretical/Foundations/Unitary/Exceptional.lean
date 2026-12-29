import Theoretical.Foundations.Unitary.CentralAction
import Theoretical.Foundations.Unitary.OrthogonalMean
import Theoretical.Foundations.GroupActions.CentralPair

/-! # The exceptional subgroup controls the norm on each central summand -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem overlap (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (v : H) :
    (⟪v,act ρ g v⟫_ℂ).re ≤ ‖v‖^2 := by
  apply (Complex.re_le_norm _).trans
  rw [pow_two]
  simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) v (act ρ g v)

theorem zero_overlap [Fintype X] (hc : CentralPair i j c) (hx : Fixed (ρ.comp i) v)
    {y : Y} (h : mean (ρ.comp (c y)) v = 0) : ⟪v,act ρ (j y) v⟫_ℂ = 0 := by
  have he := mean_inner hx (act ρ (j y) v)
  rw [central_mean hc hx,h,map_zero,inner_zero_left] at he
  rw [← inner_conj_symm,← he,map_zero]

theorem split_bound [Fintype X] [Fintype Y] (hc : CentralPair i j c) {p m : ℕ}
    (hp : Nat.Prime p) (hn : Fintype.card Y = p^m) (hx : Fixed (ρ.comp i) v)
    (ho : Away ρ v) (hs : ∀ y, Split ρ c v y) :
    (p:ℝ)*‖mean (ρ.comp j) v‖^2 ≤ ‖v‖^2 := by
  obtain ⟨S,hS⟩ := exceptional hc ρ v
  by_cases ht : S = ⊤
  · have hy := passive hc hx (fun y => (hS y).mp (by rw [ht];exact Subgroup.mem_top _))
    rw [← mean_energy,ho _ hy,Complex.zero_re,mul_zero]
    exact sq_nonneg _
  have hh (y : Y) : (⟪v,act ρ (j y) v⟫_ℂ).re ≤
      (if y ∈ S then (1:ℝ) else 0)*‖v‖^2 := by
    split
    · rw [one_mul]
      exact overlap _ _ _
    · rename_i hy
      have hz : mean (ρ.comp (c y)) v = 0 := by
        refine (hs y).resolve_left fun he => hy ((hS y).mpr ?_)
        rw [← he]
        exact mean_fixed _ _
      rw [zero_overlap hc hx hz,zero_mul,Complex.zero_re]
  have hm := sum_le_sum (s := univ) (fun y _ => hh y)
  rw [← Finset.sum_mul,Finset.sum_boole] at hm
  have ht' : (univ.filter fun y => y ∈ S).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun y => y ∈ S)).symm
  rw [ht'] at hm
  have he := mean_expansion (ρ.comp j) v
  simp only [restrict] at he
  rw [← he] at hm
  have hf : (p:ℝ) * (Nat.card S:ℝ) ≤ Fintype.card Y := by exact_mod_cast proper_fraction hp hn ht
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Y:ℝ) by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg p)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)

end BoundaryDomains.VectorAction
