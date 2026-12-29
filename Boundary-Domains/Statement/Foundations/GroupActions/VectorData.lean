import Statement.Foundations.Groups.GroupData

/-! # Right actions and the orthogonal average of a finite unitary representation -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

def act (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) : H ≃ₗᵢ[ℂ] H := ρ g⁻¹

def mean [Fintype G] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Module.End ℂ H :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g, (act ρ g).toLinearEquiv.toLinearMap

def Fixed (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Prop := ∀ g, act ρ g v = v

def Away (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Prop :=
  ∀ w, Fixed ρ w → ⟪v,w⟫_ℂ = 0

def Split [Fintype X] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (c : Y → X →* G) (v : H) (y : Y) : Prop :=
  mean (ρ.comp (c y)) v = v ∨ mean (ρ.comp (c y)) v = 0

end BoundaryDomains.VectorAction
