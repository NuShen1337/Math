import Statement.Foundations.FiniteTestRational.Faddeev
import Theoretical.Foundations.FiniteTestRational.ElementCount

/-! # The trace of a single diagonal step -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem diagonal_trace (x : Fin d → ℝ) (k : ℕ) :
    ((diagonal fun i => (x i:ℂ)) * diagonal (without x k)).trace =
      (↑((k+1).factorial) : ℂ) * ↑(elementary x univ (k+1)) := by
  rw [diagonal_mul_diagonal,trace_diagonal]
  have hc := count_one x univ k
  have he := congrArg (fun a : ℝ => (a : ℂ)) hc
  simp only [without]
  push_cast at he ⊢
  calc
    _ = (k.factorial : ℂ) *
        ∑ i, (x i:ℂ) * ↑(elementary x (univ.erase i) k) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he,Nat.factorial_succ]; push_cast; ring

end BoundaryDomains.FiniteTest
