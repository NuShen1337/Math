import Theoretical.Foundations.FiniteTestSteps.TableRun

/-! # A finite search over all positive dimensions and clearing denominators -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem nested_scan (real : Bool) :
    Computes Zero (fun x : TestData × ℕ =>
      ∃ d ≤ x.1.2.1, 0 < d ∧
        ∃ b ≤ x.2, available real ((x.1.1,d,x.1.2.2),b)) := by
  have hp : Run Zero (fun p : ((TestData × ℕ) × ℕ) × ℕ => p.1.1.1) := Run.fst.left.left
  have hd : Run Zero (@Prod.snd (TestData × ℕ) ℕ) := Run.snd
  have ha := (available_run real).comp
    ((hp.left.pair (Run.fst.right.pair hp.right.right)).pair Run.snd)
  exact (((Run.const 0).nlt hd).and
    (ha.ex_le Run.fst.right)).ex_le Run.id.left.right.left

end BoundaryDomains.FiniteTest
