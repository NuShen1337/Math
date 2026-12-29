import Theoretical.Foundations.FiniteTestCost.CoefficientLimit

/-! # Bounded residual entries suffice for the full sign test -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem powerLimit_ge (d : ℕ) : 13 ≤ powerLimit d := by
  unfold powerLimit
  omega

theorem norm_bound (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r) (hm : Small M (r^4))
    (hx : ‖(x:ℂ)‖ ≤ r^3) :
    Budget (normGate M x) (residualCount d) (r^powerLimit d) := by
  have h := powerLimit_ge d
  have hs := pow_mul_size hx hx
  have hl := (scale_small hs (power_identity r d)).pow_raise hr (by decide : 3+3+0 ≤ 9)
  have hp := product_small hr hd hm.adjoint hm
  unfold normGate residualCount
  refine ((store_bound hs).grow hr (by omega)).next ?_
  refine ((power_scale hs (power_identity r d)).grow hr (by omega)).next ?_
  refine ((transpose_bound hm).grow hr (by omega)).next ?_
  simp only [value_transpose]
  refine ((product_bound hr hd hm.adjoint hm).grow hr (by omega)).next ?_
  simp only [value_scale,value_product]
  refine ((power_subtract hr hl hp).grow hr (by omega)).next ?_
  simp only [value_difference]
  exact coefficients_bound hr hd (power_difference hr hl hp)

end BoundaryDomains.FiniteVerify
