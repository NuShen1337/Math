import Theoretical.Foundations.FiniteTest.EncodeEquations

/-! # Producing the polynomial for an explicit graph and rational inputs -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A : Type} [Alphabet A] {d : A → ℕ} {T : A → Graph} {z t : A → ℚ}

theorem emit_formula (real : Bool) (hT : Run Zero T) (hd : Run Zero d)
    (hz : Run Zero z) (ht : Run Zero t) :
    Run Zero (fun x => formula real (T x) (d x) (z x) (t x)) :=
  run_plus.comp ((emit_margin hT.order hd ht).pair (run_plus.comp
    ((term_sum hT.order (emit_vertex real (hd.comp Run.fst) Run.snd)).pair
      (term_sum hT.order (term_sum (hT.order.comp Run.fst)
        (emit_edge (hT.comp Run.fst.left) (hd.comp Run.fst.left) (hz.comp Run.fst.left)
          Run.fst.right Run.snd))))))

theorem emit_cap (real : Bool) (hT : Run Zero T) (hd : Run Zero d)
    (hz : Run Zero z) (ht : Run Zero t) :
    Run Zero (fun x => capsFormula real (T x) (d x) (z x) (t x)) :=
  term_prod hd (emit_formula real (hT.comp Run.fst) Run.snd.succ (hz.comp Run.fst)
    (ht.comp Run.fst))

end BoundaryDomains.FiniteTest
