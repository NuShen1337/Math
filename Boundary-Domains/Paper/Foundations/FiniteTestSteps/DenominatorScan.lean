import Paper.Foundations.FiniteTestRational.ArraySearch
import Theoretical.Foundations.FiniteTestSteps.BudgetForm

/-! # Finite search with two caps and enumeration without a denominator cap -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem bounded_run (real : Bool) : Computes Zero (boundedInput real) := by
  have hx : Run Zero (@id (TestData × ℕ)) := Run.id
  refine (((Run.const 0).nlt hx.left.right.right.right.left).and
    (nested_scan real)).ext ?_
  exact fun x => and_congr_right fun hq => (capped_search real x.1.1 hq).symm

theorem list_numbers (real : Bool) :
    Lists Zero (fun x : TestData => 0 < x.2.2.2.1 ∧
      Reaches (subfield real) x.1.G.Adj ((x.2.2.1:ℝ)/x.2.2.2.1) x.2.2.2.2 x.2.1) := by
  have hx : Run Zero (@id TestData) := Run.id
  have h := ((Run.const 0).nlt hx.right.right.right.left).lists
  have hu := ((Run.const 0).nlt hx.right.left).lists
  exact (h.and (hu.and (available_run real).lists.exists_code)).ext
    fun x => and_congr_right fun hq => (unbounded_search real x.1 hq).symm

end BoundaryDomains.FiniteTest
