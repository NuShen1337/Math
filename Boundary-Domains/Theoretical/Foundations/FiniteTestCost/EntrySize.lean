import Theoretical.Foundations.FiniteTestCost.ProductSize

/-! # Elementary bounds with a common exponent for a sequence of operations -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem Budget.grow {x : Trace A} (hx : Budget x c (r^a)) (hr : 2 ≤ r) (h : a ≤ b) :
    Budget x c (r^b) :=
  hx.widen le_rfl (high hr h)

theorem power_trace (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r) (hm : Small M (r^a)) :
    Budget (diagonalTotal M) (d+1) (r^(a+1)) :=
  (trace_bound (pow_nonneg (by linarith : 0 ≤ r) _) hm).widen le_rfl (next_power hr hd _)

theorem power_scale (hx : ‖(x:ℂ)‖ ≤ r^a) (hm : Small M (r^b)) :
    Budget (scaleBy x M) (matrixCount d) (r^(a+b)) :=
  (scale_bound hx hm).widen le_rfl (pow_add _ _ _).symm.le

theorem power_subtract (hr : 2 ≤ r) (hm : Small M (r^a)) (hn : Small N (r^a)) :
    Budget (difference M N) (matrixCount d) (r^(a+1)) :=
  (subtract_bound hm hn).widen le_rfl (next_power hr hr _)

theorem power_difference (hr : 2 ≤ r) (hm : Small M (r^a)) (hn : Small N (r^a)) :
    Small (M-N) (r^(a+1)) :=
  (hm.sub hn).raise (next_power hr hr _)

theorem power_identity (r : ℝ) (d : ℕ) : Small (1 : IntBlock d) (r^0) := by
  rw [pow_zero]
  exact small_identity d

end BoundaryDomains.FiniteVerify
