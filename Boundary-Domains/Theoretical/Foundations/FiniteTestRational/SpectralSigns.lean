import Theoretical.Foundations.FiniteTestRational.TotalProduct

/-! # A negative eigenvalue forces a negative coefficient -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem sign_criterion (x : Fin d → ℝ) :
    (∀ k < d, 0 ≤ elementary x univ (k+1)) ↔ 0 ≤ x := by
  constructor
  · intro h i
    by_contra! he
    have ht : 0 < -x i := neg_pos.mpr he
    have hp := product_positive x univ ht (by simpa using h)
    have hz : (∏ j, (x j + -x i)) = 0 := prod_eq_zero (mem_univ i) (add_neg_cancel _)
    exact hp.ne' hz
  · intro h k _
    exact sum_nonneg fun _ _ => prod_nonneg fun i _ => h i

end BoundaryDomains.FiniteTest
