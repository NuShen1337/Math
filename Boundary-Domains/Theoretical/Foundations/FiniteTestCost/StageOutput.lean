import Theoretical.Foundations.FiniteTestCost.BasicOutput
import Statement.Foundations.FiniteTestCost.PowerTrace

/-! # The program computes the scaled matrix recursion exactly -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_step (M D : IntBlock d) (k : ℕ) :
    (step M k D).result = (M*D).trace • (1 : IntBlock d) - ((k+1 : ℕ):GaussianInt) • (M*D) := by
  simp only [step,Trace.next,value_product,value_scale,value_total,value_difference]

theorem value_stages (M : IntBlock d) (k : ℕ) :
    (stages M k).result = iterateMatrix M k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stages,Trace.next,value_step,ih,iterateMatrix]

end BoundaryDomains.FiniteVerify
