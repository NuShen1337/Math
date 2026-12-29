import Theoretical.Inverse.Potential.OrbitSums

/-! # Convergence and quantitative bounds for the two orbit series -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real

variable (L : Curve)

theorem orbit_series :
    Summable (fun j => (L.orderAt j)^(2-L.δ)) ∧
    (∑' j, (L.orderAt j)^(2-L.δ)) ≤ 8/(7*L.c*L.γ) ∧
    Summable (fun j => L.orderAt j * L.ratio (L.orderAt j)^2) ∧
    (∑' j, L.orderAt j * L.ratio (L.orderAt j)^2) ≤ (27/10:ℝ)*L.γ/L.c := by
  have h₁ := summable_of_sum_range_le
    (fun j => Real.rpow_nonneg (L.order_closed j).1 (2-L.δ)) L.first_orbit_sum
  have h₂ := summable_of_sum_range_le (fun j =>
    mul_nonneg (L.order_closed j).1 (sq_nonneg (L.ratio (L.orderAt j)))) L.second_orbit_sum
  exact ⟨h₁,le_of_tendsto h₁.hasSum.tendsto_sum_nat (Eventually.of_forall L.first_orbit_sum),
    h₂,le_of_tendsto h₂.hasSum.tendsto_sum_nat (Eventually.of_forall L.second_orbit_sum)⟩

end BoundaryDomains.Clock.Curve
