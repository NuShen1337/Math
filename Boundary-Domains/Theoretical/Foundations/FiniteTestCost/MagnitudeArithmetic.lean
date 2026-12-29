import Theoretical.Foundations.FiniteTestCost.MatrixNorms
import Statement.Foundations.FiniteTestCost.Counts

/-! # Keeping a common base in bit-length estimates -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem high (hr : 2 ≤ r) (h : a ≤ b) : r^a ≤ r^b :=
  pow_le_pow_right₀ (by linarith) h

theorem next_power (hr : 2 ≤ r) (hu : u ≤ r) (a : ℕ) : u*r^a ≤ r^(a+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hu (pow_nonneg (by linarith) _)

theorem pow_mul_size (hu : ‖(x:ℂ)‖ ≤ r^a) (hv : ‖(y:ℂ)‖ ≤ r^b) :
    ‖((x*y:GaussianInt):ℂ)‖ ≤ r^(a+b) :=
  (two_mul_size hu hv).trans_eq (pow_add _ _ _).symm

theorem Small.pow_size (hm : Small M r) : Small M (r^1) := by
  rwa [pow_one]

theorem Small.pow_raise (hm : Small M (r^a)) (hr : 2 ≤ r) (h : a ≤ b) :
    Small M (r^b) :=
  hm.raise (high hr h)

end BoundaryDomains.FiniteVerify
