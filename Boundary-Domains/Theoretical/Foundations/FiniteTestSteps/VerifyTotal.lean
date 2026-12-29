import Theoretical.Foundations.FiniteTestSteps.CodedBlocks
import Theoretical.Foundations.FiniteTestSteps.ReadableProduct
import Theoretical.Foundations.Oracle.BoundedSum
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # A rational comparison against the exact total trace -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem check_total :
    Computes Zero (fun x : Supplied => x.1.2.2.2.2*x.1.2.1*x.2.1 ≤
      ∑ v : Fin x.1.1.n, reQ (numerator x v).trace) := by
  have hx : Run Zero (@id Supplied) := Run.id
  have hn := hx.left.right
  have ht := (hn.right.right.right.qmul hn.left.toRat).qmul hx.right.left.toRat
  have hu := (numerator_read (hx.comp Run.fst) Run.snd).trace (hn.left.comp Run.fst)
  exact (ht.qle ((reQ_run.comp hu).qsum hx.left.left.order)).ext fun x => by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl

end BoundaryDomains.FiniteTest
