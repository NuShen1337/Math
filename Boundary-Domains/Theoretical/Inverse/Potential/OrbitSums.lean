import Theoretical.Inverse.Potential.StepCharge

/-! # Finite sums of both losses along the whole orbit -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real

variable (L : Curve)

theorem first_orbit_sum (n : ℕ) :
    (∑ j ∈ range n,(L.orderAt j)^(2-L.δ)) ≤ 8/(7*L.c*L.γ) := by
  have h := sum_le_sum (s:=range n) fun j _ => L.step_loss j
  rw [← mul_sum,sum_range_sub'] at h
  have hc := L.c_pos
  have hg := L.gamma_pos
  rw [le_div_iff₀ (by positivity)]
  unfold gapFactor at h
  linarith only [h,(L.order_mem 0).2,(L.order_closed n).1]

theorem second_orbit_sum (n : ℕ) :
    (∑ j ∈ range n,L.orderAt j * L.ratio (L.orderAt j)^2) ≤ (27/10:ℝ)*L.γ/L.c := by
  have h := sum_le_sum (s:=range n) fun j _ => L.potential_drop j
  rw [sum_range_sub' (fun i => L.potential ((L.orderAt i)^L.δ))] at h
  have h₁ := (L.potential_interval (L.fraction_interval n)).1
  have h₂ := (L.potential_interval (L.fraction_interval 0)).2
  have he : (16/17:ℝ)*(93/100:ℝ)^2 *
      ((∑ j ∈ range n,L.orderAt j * L.ratio (L.orderAt j)^2)*L.c) ≤ 2*L.γ := by
    refine le_trans (le_of_eq ?_) (h.trans (by linarith))
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [le_div_iff₀ L.c_pos]
  linarith only [he,L.gamma_pos]

end BoundaryDomains.Clock.Curve
