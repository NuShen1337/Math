import Theoretical.Foundations.FiniteTestCost.EdgeLimit

/-! # Checking the score using only bounded signed arithmetic -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r : ℝ} {b p q : ℕ} {U : Fin n → IntBlock d} {t : ℚ}

theorem score_bound (h : Height r b p q t U) :
    Budget (total b t U) (scoreCount n d) (r^powerLimit d) := by
  have hr := h.base
  have hd := h.order
  have hz := powerLimit_ge d
  have hv (v : Fin n) := trace_small hr hd (h.entries v).pow_size
  have hu := (abs_sum hv).trans (next_power hr h.vertices _)
  have hl : ‖((t.num:GaussianInt):ℂ)‖ ≤ r^1 := by rw [sign_size,pow_one]; exact h.numerator
  have hx := pow_mul_size hl (nat_power hd)
  have hy := pow_mul_size hx (nat_power h.denominator)
  have ht := pow_mul_size (nat_power h.divisor) hu
  unfold total scoreCount
  refine ((wires_bound fun i => power_trace hr hd (h.entries i).pow_size).grow hr
    (by omega)).next ?_
  simp only [wires,value_total]
  have hsum := count_addAll _ (pow_nonneg (by linarith : 0 ≤ r) _) hv
  refine (hsum.widen le_rfl ((next_power hr h.vertices _).trans (high hr (by omega)))).next ?_
  simp only [value_addAll]
  refine ((store_bound hx).grow hr (by omega)).next ?_
  refine ((store_bound hy).grow hr (by omega)).next ?_
  exact ((store_bound ht).grow hr (by omega)).next (bit_bound _ _)

end BoundaryDomains.FiniteVerify
