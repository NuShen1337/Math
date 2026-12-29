import Theoretical.Foundations.FiniteTest.ArrayConstructor

/-! # Matrix multiplication as a bounded sum -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {A : Type} [Alphabet A] {p q : A → ArrayExpr}
  {d : A → ℕ} {z : A → ℚ}

theorem Draws.add (hp : Draws p) (hq : Draws q) : Draws (fun a => plus (p a) (q a)) :=
  emit_sum hp hq

theorem Draws.mul (hp : Draws p) (hq : Draws q) (hd : Run Zero d) :
    Draws (fun a => times (d a) (p a) (q a)) := by
  have hm : Run Zero (fun w : ((A × ℕ) × ℕ) × ℕ => p w.1.1.1 w.1.1.2 w.2) :=
    hp.run Run.fst.left.left Run.fst.left.right Run.snd
  have hn : Run Zero (fun w : ((A × ℕ) × ℕ) × ℕ => q w.1.1.1 w.2 w.1.2) :=
    hq.run Run.fst.left.left Run.snd Run.fst.right
  exact emit_csum (hd.comp Run.fst.left) (emit_prod hm hn)

theorem Draws.equalities (hp : Draws p) (hq : Draws q) (hd : Run Zero d) :
    Run Zero (fun a => entries (d a) (p a) (q a)) :=
  term_sum hd (term_sum (hd.comp Run.fst) (emit_gap hp hq))

theorem Draws.imaginary (hp : Draws p) (hd : Run Zero d) :
    Run Zero (fun a => imag (d a) (p a)) :=
  term_sum hd (term_sum (hd.comp Run.fst) (term_sq (Run.right hp)))

theorem Draws.norm (hp : Draws p) (hq : Draws q) (hd : Run Zero d) (hz : Run Zero z) :
    Run Zero (fun a => normTest (d a) (z a) (p a) (q a)) :=
  ((hp.adjoint.mul hp hd).add (hq.adjoint.mul hq hd)).equalities (emit_target hz) hd

end BoundaryDomains.FiniteTest
