import Theoretical.Foundations.Unitary.VectorAverage

/-! # Squared norm and orthogonality of a unitary average -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem fixed_inner_right (h : Fixed ρ w) (g : G) (v : H) :
    ⟪act ρ g v,w⟫_ℂ = ⟪v,w⟫_ℂ := by
  have he := (act ρ g).inner_map_map v w
  rwa [h g] at he

theorem fixed_inner_left (h : Fixed ρ w) (g : G) (v : H) :
    ⟪w,act ρ g v⟫_ℂ = ⟪w,v⟫_ℂ := by
  have he := (act ρ g).inner_map_map w v
  rwa [h g] at he

theorem Away.mean_away [Fintype X] (h : Away ρ v) (i : X →* G) :
    Away ρ (mean (ρ.comp i) v) := by
  intro w hw
  rw [mean_apply,inner_smul_left,sum_inner]
  simp only [restrict,fixed_inner_right hw,h _ hw,Finset.sum_const_zero,mul_zero]

variable [Fintype G]

theorem mean_inner (h : Fixed ρ w) (v : H) : ⟪mean ρ v,w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [mean_apply,inner_smul_left,sum_inner]
  simp only [fixed_inner_right h,Finset.sum_const,card_univ,map_inv₀,map_natCast,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast (Fintype.card_pos (α := G)).ne')]

theorem mean_energy (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    (⟪v,mean ρ v⟫_ℂ).re = ‖mean ρ v‖^2 := by
  rw [← mean_inner (mean_fixed ρ v) v,inner_self_eq_norm_sq_to_K]
  change (((‖mean ρ v‖:ℝ):ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem energy_deficit (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    ‖v-mean ρ v‖^2 = ‖v‖^2-‖mean ρ v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖v‖^2 - 2*(⟪v,mean ρ v⟫_ℂ).re + ‖mean ρ v‖^2 = _
  rw [mean_energy]
  ring

theorem mean_expansion (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    (Fintype.card G:ℝ)*‖mean ρ v‖^2 = ∑ g, (⟪v,act ρ g v⟫_ℂ).re := by
  rw [← mean_energy,mean_apply,inner_smul_right,inner_sum,← Complex.re_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    mul_inv_cancel_left₀ (by exact_mod_cast (Fintype.card_pos (α := G)).ne')]

end BoundaryDomains.VectorAction
