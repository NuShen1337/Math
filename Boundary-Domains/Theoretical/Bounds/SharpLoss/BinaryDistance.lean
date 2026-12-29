import Theoretical.Bounds.Binary.EntropyStep

/-! # Simultaneous use of both coordinates in the binary comparison -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Real
open scoped Matrix Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] {w p : (A → Bool) → ℝ} {m k K Δ : ℕ}
variable {V E : Type} [Fintype E] {l r : E → V} {W : E → Weight A}

theorem sign_difference {a b c d : ℝ} (h : a^2 + b^2 = 1) (g : c^2 + d^2 = 1) :
    ((a^2-b^2)-(c^2-d^2))^2 ≤ 4*((a-c)^2+(b-d)^2) := by
  have he : (a+c)^2+(b+d)^2 ≤ 4 := by
    nlinarith only [h,g,sq_nonneg (a-c),sq_nonneg (b-d)]
  have hh := mul_le_mul_of_nonneg_right he (add_nonneg (sq_nonneg (a-c)) (sq_nonneg (b-d)))
  linarith only [hh,sq_nonneg ((a+c)*(b-d)+(b+d)*(a-c))]

theorem binary_four {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1) :
    ((2*u-1)-(2*v-1))^2 ≤ 4*(u*Real.log (u/v)+(1-u)*Real.log ((1-u)/(1-v))) := by
  have hu₀ := sub_pos.mpr hu'
  have hv₀ := sub_pos.mpr hv'
  have h := sign_difference (a:=√u) (b:=√(1-u)) (c:=√v) (d:=√(1-v))
    (by rw [sq_sqrt hu.le,sq_sqrt hu₀.le];ring)
    (by rw [sq_sqrt hv.le,sq_sqrt hv₀.le];ring)
  rw [sq_sqrt hu.le,sq_sqrt hu₀.le,sq_sqrt hv.le,sq_sqrt hv₀.le] at h
  linarith only [log_square hu hv,log_square hu₀ hv₀,h]

end BoundaryDomains.Bounds.Local
