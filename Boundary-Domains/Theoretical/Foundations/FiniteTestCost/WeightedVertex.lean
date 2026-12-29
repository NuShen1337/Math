import Theoretical.Foundations.FiniteTestCost.EdgeLimit

/-! # Cost and intermediate sizes of all projection and coefficient tests -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem projection_bound (real : Bool) (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hb : (b:ℝ) ≤ r) (hm : Small M r) :
    Budget (vertex real b M) (projectionCount d) (r^powerLimit d) := by
  have h := powerLimit_ge d
  unfold vertex projectionCount joinCount
  refine ((transpose_bound hm.pow_size).grow hr (by omega)).next ?_
  refine ((product_bound hr hd hm.pow_size hm.pow_size).grow hr (by omega)).next ?_
  refine ((power_scale (nat_power hb) hm.pow_size).grow hr (by omega)).next ?_
  exact both_bound (same_bound _ _ _) (both_bound (same_bound _ _ _)
    (verify_bound fun _ _ => bit_bound _ _))

end BoundaryDomains.FiniteVerify
