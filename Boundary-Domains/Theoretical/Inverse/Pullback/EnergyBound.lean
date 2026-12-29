import Theoretical.Inverse.Pullback.EnergyRange

/-! # A trace estimate from the rank of an error -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R]

theorem Metric.trace_cap (m : Metric D) (h : Bound D a A) :
    D.tr A ≤ ((a+1)/2)*D.rk A := by
  let P := D.rs A
  have hp : IsStarProjection P := D.proj _
  have hf : A*P=A := D.fixed _
  have hv := h.2 P
  rw [hf,energy_proj D hp] at hv
  have ht := m.pos (P-A)
  rw [energy,star_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,m.adjoint A P,
    sa hp,sq hp,D.cyclic P,hf] at ht
  change D.tr (star A*A) ≤ _ at hv
  change _ ≤ _ * D.tr P
  linarith

theorem Metric.trace_error (m : Metric D) (h : Bound D a A) (hx : D.rk A ≤ x) :
    D.tr A ≤ ((a+1)/2)*x :=
  (m.trace_cap h).trans (mul_le_mul_of_nonneg_left hx (by linarith [h.1]))

end BoundaryDomains.Controller
