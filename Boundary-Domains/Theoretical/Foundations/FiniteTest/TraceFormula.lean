import Statement.Foundations.FiniteTest.RealAssignment
import Theoretical.Foundations.FiniteTest.ZeroLaws

/-! # The polynomial expression for the unnormalized total trace -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem traces_value (x : Assignment) (T : Graph) (d : ℕ) :
    (traces T.n d).evaluate x = ∑ v, (decoded x T d v).trace.re := by
  simp only [traces,num_value,Matrix.trace,Complex.re_sum]
  rfl

theorem const_sum (x : Assignment) (d : ℕ) (t : ℚ) :
    (Term.total d (fun _ => .const t)).evaluate x = (d:ℝ) * t := by
  simp [num_value,Term.evaluate]

theorem score_check (x : Assignment) (T : Graph) (d : ℕ) (t : ℚ) :
    0 ≤ (totalTest T.n d t).evaluate x ∧ ((totalTest T.n d t).evaluate x = 0 ↔
      (∑ v, (decoded x T d v).trace.re) = (d:ℝ)*t + (slack.evaluate x)^2) := by
  have h := gap_zero x (traces T.n d) ((Term.total d fun _ => .const t).plus slack.sq)
  rw [traces_value x T,Term.evaluate,const_sum,sq_value] at h
  exact h

end BoundaryDomains.FiniteTest
