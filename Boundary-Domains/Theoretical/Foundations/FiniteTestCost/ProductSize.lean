import Theoretical.Foundations.FiniteTestCost.MatrixGate
import Theoretical.Foundations.FiniteTestCost.ColumnProduct
import Theoretical.Foundations.FiniteTestCost.MagnitudeArithmetic

/-! # The cost of a product, including all partial sums -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem product_bound (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hm : Small M (r^a)) (hn : Small N (r^b)) :
    Budget (product M N) (productCount d) (r^(a+b+1)) := by
  apply arrange_bound
  intro i j
  have hs (k : Fin d) : ‖((M i k*N k j:GaussianInt):ℂ)‖ ≤ r^(a+b) :=
    pow_mul_size (hm i k) (hn k j)
  have hv := wires_bound (fun k => store_bound (hs k))
  refine (hv.widen le_rfl (high hr (Nat.le_succ _))).next ?_
  exact (count_addAll _ (pow_nonneg (by linarith : 0 ≤ r) (a+b)) hs).widen le_rfl
    (next_power hr hd _)

theorem product_small (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hm : Small M (r^a)) (hn : Small N (r^b)) :
    Small (M*N) (r^(a+b+1)) := by
  refine (hm.product hn).raise ?_
  rw [← pow_add]
  exact next_power hr hd _

theorem trace_small (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r) (hm : Small M (r^a)) :
    ‖(M.trace:ℂ)‖ ≤ r^(a+1) :=
  hm.trace.trans (next_power hr hd _)

theorem scale_small (hx : ‖(x:ℂ)‖ ≤ r^a) (hm : Small M (r^b)) :
    Small (x • M) (r^(a+b)) :=
  (hm.scaled hx).raise (pow_add _ _ _).symm.le

end BoundaryDomains.FiniteVerify
