import Statement.Foundations.GroupActions.VectorData

/-! # Averaging on an arbitrary complex inner product space -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem unit (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : act ρ 1 v = v := by
  rw [act,inv_one,map_one]
  rfl

theorem product (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g h : G) (v : H) :
    act ρ (g*h) v = act ρ h (act ρ g v) := by
  rw [act,mul_inv_rev,map_mul]
  rfl

theorem restrict (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (i : X →* G) (x : X) :
    act (ρ.comp i) x = act ρ (i x) := by
  rw [act,act,MonoidHom.comp_apply,map_inv]

theorem fixed_iff : Fixed ρ v ↔ ∀ g, ρ g v = v := by
  constructor
  · intro h g
    simpa only [act,inv_inv] using h g⁻¹
  · exact fun h g => h g⁻¹

theorem fixed_inv {g : G} (h : act ρ g v = v) : act ρ g⁻¹ v = v := by
  have hh := product ρ g g⁻¹ v
  rwa [mul_inv_cancel,unit,h,eq_comm] at hh

theorem Fixed.sub (h : Fixed ρ v) (e : Fixed ρ w) : Fixed ρ (v-w) := by
  intro g
  rw [map_sub,h g,e g]

theorem Away.sub (h : Away ρ v) (e : Away ρ w) : Away ρ (v-w) := by
  intro x hx
  rw [inner_sub_left,h x hx,e x hx,sub_zero]

variable [Fintype G]

theorem mean_apply (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    mean ρ v = (Fintype.card G : ℂ)⁻¹ • ∑ g, act ρ g v := by
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem mean_fixed (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Fixed ρ (mean ρ v) := by
  intro g
  rw [mean_apply,map_smul,map_sum]
  simp only [← product]
  rw [show (∑ h, act ρ (h*g) v) = ∑ h, act ρ h v from
    Equiv.sum_comp (Equiv.mulRight g) (fun h => act ρ h v)]

theorem Fixed.mean_eq (h : Fixed ρ v) : mean ρ v = v := by
  rw [mean_apply]
  unfold Fixed at h
  simp only [h,Finset.sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  exact_mod_cast (Fintype.card_pos (α := G)).ne'

end BoundaryDomains.VectorAction
