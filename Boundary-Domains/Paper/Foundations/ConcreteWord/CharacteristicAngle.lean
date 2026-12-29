import Paper.Foundations.Groups.RootWord
import Paper.Foundations.Unitary.GroupAngle

/-! # The fixed-space angle for the two root subgroups of the printed table -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms RankCost LocalRepair Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {d : ℕ} {T U V : Table d}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem characteristic_angle (ρ : LocalTable Order →* (H ≃ₗᵢ[ℂ] H)) {v w : H}
    (hx : ∀ x, ρ (left Order x) v = v) (hy : ∀ y, ρ (right Order y) w = w)
    (ho : ∀ u, (∀ g, ρ g u = u) → ⟪v,u⟫_ℂ = 0) :
    ‖⟪v,w⟫_ℂ‖ ≤ (Real.sqrt Order)⁻¹ * ‖v‖ * ‖w‖ := by
  exact VectorAction.group_angle central_pair characteristic_prime root_count ρ hx hy ho

end BoundaryDomains.RootTable
