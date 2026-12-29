import Theoretical.Foundations.FiniteTest.EncodeFormula
import Theoretical.Foundations.FiniteTest.QueryMeaning

/-! # Real closed field decision at an explicit finite order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem query_decidable (h : RealDecision) : Computes Zero query := by
  have hn : Run Zero (fun p : Query => p.2.1) := Run.snd.left
  have hz : Run Zero (fun p : Query => p.2.2.1) := Run.snd.right.left
  have he := emit_formula false Run.fst hn hz Run.snd.right.right
  exact (((Run.const 0).nlt hn).and ((Run.const 0).qle hz) |>.and
    (Computes.comp h he)).ext (fun p => (threshold_iff p).symm)

end BoundaryDomains.FiniteTest
