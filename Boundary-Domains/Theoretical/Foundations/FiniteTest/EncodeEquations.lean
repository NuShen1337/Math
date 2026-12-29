import Theoretical.Foundations.FiniteTest.ArrayProduct
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # Effective construction of all local constraints -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A : Type} [Alphabet A] {n d a b : A → ℕ} {T : A → Graph} {z t : A → ℚ}

theorem emit_vertex (real : Bool) (hd : Run Zero d) (ha : Run Zero a) :
    Run Zero (fun x => vertexTest real (d x) (a x)) := by
  have hp := emit_input ha
  have he : Run Zero (fun x => if real then imag (d x) (input (a x)) else Term.const 0) := by
    cases real
    · exact Run.const _
    · exact hp.imaginary hd
  exact run_plus.comp ((hp.adjoint.equalities hp hd).pair
    (run_plus.comp (((hp.mul hp hd).equalities hp hd).pair he)))

theorem emit_edge (hT : Run Zero T) (hd : Run Zero d) (hz : Run Zero z)
    (ha : Run Zero a) (hb : Run Zero b) :
    Run Zero (fun x => edgesTest (T x) (d x) (z x) (a x) (b x)) :=
  (hT.edge ha hb).ite (((emit_input ha).mul (emit_input hb) hd).norm
    (emit_coords 2 ha hb) hd hz) (Run.const _)

theorem emit_trace (hn : Run Zero n) (hd : Run Zero d) :
    Run Zero (fun x => traces (n x) (d x)) := by
  have hi : Draws (fun p : A × ℕ => input p.2) := emit_input Run.snd
  exact term_sum hn (term_sum (hd.comp Run.fst) (hi.run Run.fst Run.snd Run.snd).left)

theorem emit_margin (hn : Run Zero n) (hd : Run Zero d) (ht : Run Zero t) :
    Run Zero (fun x => totalTest (n x) (d x) (t x)) :=
  term_gap (emit_trace hn hd) (run_plus.comp
    ((term_sum hd (run_const.comp (ht.comp Run.fst))).pair (Run.const _)))

end BoundaryDomains.FiniteTest
