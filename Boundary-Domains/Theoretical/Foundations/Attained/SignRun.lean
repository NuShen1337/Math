import Theoretical.Foundations.Attained.CircuitEval
import Statement.Foundations.Attained.WordPairs

/-! # Testing compatibility and comparing all selected predecessors -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y q g j : A → ℕ} {a : A → Board}

theorem check_preserves (hg : Run Zero g) (hq : Run Zero q)
    (hx : Run Zero x) (hy : Run Zero y) (hj : Run Zero j) :
    Computes Zero (fun u => preserves (g u) (q u) (x u) (y u) (j u)) := by
  have hi : Run Zero (@Prod.snd A ℕ) := Run.snd
  have hr := ((hq.comp Run.fst).nsub (Run.const 1)).nsub hi
  exact ((arc_test (hg.comp Run.fst) hi (hj.comp Run.fst)).imp
    (((hx.comp Run.fst).bit hr).imp ((hy.comp Run.fst).bit hr))).all_lt hq

theorem check_passes (ha : Run Zero a) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => passes (a u) (x u) (y u)) := by
  have hi : Run Zero (@Prod.snd A ℕ) := Run.snd
  have hc : Run Zero (@Prod.fst A ℕ) := Run.fst
  have hr := ((ha.left.comp hc).nsub (Run.const 1)).nsub hi
  have p := check_preserves (ha.right.left.left.comp hc) (ha.left.comp hc)
    (hx.comp hc) (hy.comp hc) hi
  have n := check_preserves (ha.right.left.right.comp hc) (ha.left.comp hc)
    (hy.comp hc) (hx.comp hc) hi
  exact (((hx.comp hc).bit hr).imp ((p.and n).imp ((hy.comp hc).bit hr))).all_lt ha.left

end BoundaryDomains.Attained
