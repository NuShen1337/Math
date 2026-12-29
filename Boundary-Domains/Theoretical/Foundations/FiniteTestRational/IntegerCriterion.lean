import Theoretical.Foundations.FiniteTestRational.ResidualNorm
import Theoretical.Foundations.FiniteTestRational.FaddeevMap
import Theoretical.Foundations.FiniteTestRational.FaddeevSign

/-! # A division-free finite criterion for the complex operator norm -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integer_criterion (P : IntBlock d) (n : ℕ) :
    integerTest P n ↔ ‖scalarMap P‖ ≤ (n:ℝ) := by
  rw [← residual_iff,← faddeev (residual_hermitian P n)]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [← trace_map_int,← GaussianInt.intCast_re]
  exact_mod_cast Iff.rfl

end BoundaryDomains.FiniteTest
