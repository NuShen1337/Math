import Theoretical.Foundations.WindowSearch.SelectionCode
import Theoretical.Foundations.FiniteTestSteps.TableRun
import Theoretical.Foundations.Oracle.RatArray

/-! # A decidable certificate records a score strictly above the target -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

theorem margin_test_run : Computes Zero marginTest := by
  exact ((Run.const 0).nlt Run.snd.left).and
    (((Run.const 0).nlt Run.snd.right.right.left).and
      ((Run.fst.right.right.right.qlt Run.snd.right.left).and
        ((inspect_run true).comp ((Run.fst.left.pair (Run.snd.left.pair
          (Run.fst.right.left.pair (Run.fst.right.right.left.pair
            Run.snd.right.left)))).pair Run.snd.right.right))))

end BoundaryDomains.Effective
