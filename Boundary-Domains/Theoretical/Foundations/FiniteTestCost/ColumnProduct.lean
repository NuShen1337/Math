import Theoretical.Foundations.FiniteTestCost.MatrixNorms

/-! # Accumulation bounds for traces and row by column products -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem abs_sum {g : Fin n → GaussianInt} (h : ∀ i, ‖(g i:ℂ)‖ ≤ u) :
    ‖((∑ i, g i : GaussianInt):ℂ)‖ ≤ n*u := by
  rw [map_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := univ) fun i _ => h i).trans_eq (by simp))

theorem Small.trace (hm : Small M u) : ‖(M.trace:ℂ)‖ ≤ d*u :=
  abs_sum (g := fun i => M i i) fun i => hm i i

theorem Small.product (hm : Small M u) (hn : Small N v) : Small (M*N) (d*(u*v)) := by
  intro i j
  rw [Matrix.mul_apply]
  exact abs_sum fun k => two_mul_size (hm i k) (hn k j)

end BoundaryDomains.FiniteVerify
