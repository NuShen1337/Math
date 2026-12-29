import Statement.Foundations.FiniteTestPatterns.ChooseLaws
import Theoretical.Foundations.FiniteDecision.SignalEval

/-! # Algebraic evaluation after substitution -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W) (c : J → Option I)

open RankRing
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

theorem ring_pull (X : V → R) (f : W → V) (e : Expr W) :
    ringValue (algebraMap ℂ R) X (Program.rename f e) =
      ringValue (algebraMap ℂ R) (X ∘ f) e := by
  induction e with
  | var i => rfl
  | const _ => rfl
  | add f g hf hg => rw [Program.rename,ringValue,ringValue,hf,hg]
  | mul f g hf hg => rw [Program.rename,ringValue,ringValue,hf,hg]
  | adj f hf => rw [Program.rename,ringValue,ringValue,hf]

theorem ring_family (X : V → R) (j : J) (i : I) :
    ringValue (algebraMap ℂ R) X (family q L (j,i)) =
      ringValue (algebraMap ℂ R) (X ∘ q.wire j) (L i) :=
  ring_pull X _ _

end BoundaryDomains.Template
