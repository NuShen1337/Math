import Statement.Foundations.FiniteTest.MatrixProcedure
import Theoretical.Foundations.FiniteTest.TermConstructor

/-! # Real arithmetic circuits for complex operations -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A : Type} [Alphabet A] {p q : A → Parts}

theorem emit_prod (hp : Run Zero p) (hq : Run Zero q) :
    Run Zero (fun a => prod (p a) (q a)) :=
  (run_plus.comp ((run_times.comp (hp.left.pair hq.left)).pair
    (term_neg (run_times.comp (hp.right.pair hq.right))))).pair
    (run_plus.comp ((run_times.comp (hp.left.pair hq.right)).pair
      (run_times.comp (hp.right.pair hq.left))))

theorem emit_sum (hp : Run Zero p) (hq : Run Zero q) :
    Run Zero (fun a => sum (p a) (q a)) :=
  (run_plus.comp (hp.left.pair hq.left)).pair (run_plus.comp (hp.right.pair hq.right))

theorem emit_gap (hp : Run Zero p) (hq : Run Zero q) :
    Run Zero (fun a => ((p a).1.gap (q a).1).plus ((p a).2.gap (q a).2)) :=
  run_plus.comp ((term_gap hp.left hq.left).pair (term_gap hp.right hq.right))

theorem emit_csum {f : A × ℕ → Parts} {d : A → ℕ} (hd : Run Zero d) (hf : Run Zero f) :
    Run Zero (fun a => csum (d a) (fun i => f (a,i))) :=
  (term_sum hd hf.left).pair (term_sum hd hf.right)

end BoundaryDomains.FiniteTest
