import Theoretical.Foundations.FiniteTestSteps.VerifySigns
import Theoretical.Foundations.FiniteTestSteps.VerifyEdges
import Theoretical.Foundations.FiniteTestSteps.VerifyTotal

/-! # Testing an encoded Gaussian or rational table and its target -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem inspect_run (real : Bool) : Computes Zero (inspect real) :=
  (check_signs real).and (check_edges.and check_total)

theorem limit_run {m d b : A → ℕ} (hn : Run Zero m) (hd : Run Zero d) (hb : Run Zero b) :
    Run Zero (fun a => arrayLimit (m a) (d a) (b a)) :=
  (((Run.const 2).nmul hb).nadd (Run.const 1)).npow (hn.nmul (hd.nmul hd))

theorem available_run (real : Bool) : Computes Zero (available real) := by
  have hi : Run Zero (@id (TestData × ℕ)) := Run.id
  have hl := limit_run hi.left.left.order hi.left.right.left hi.right
  have hp : Run Zero (fun p : ((TestData × ℕ) × ℕ) × ℕ => p.1.1) := Run.fst.left
  have hc := (inspect_run real).comp
    (hp.left.pair (hp.right.pair (Run.fst.right.pair Run.snd)))
  exact ((Run.const 0).nlt hi.right).and
    ((hc.ex_lt (hl.comp Run.fst)).ex_lt hl)

end BoundaryDomains.FiniteTest
