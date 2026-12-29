import Theoretical.Foundations.FiniteTestPatterns.ScalarPull

/-! # The two additional equations prescribe the signs -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W) (c : J → Option I)

open RankRing
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

theorem signs_forced (X : V ⊕ Bool → R) (j : J) (b : Bool) :
    ringValue (algebraMap ℂ R) X (family (q.switched c) (gated L) (j,.inl b)) = 0 ↔
      X (.inr b) = algebraMap ℂ R (pin b : ℂ) := by
  rw [ring_family,gated,difference_zero,ringValue,ringValue]
  rfl

theorem signs_agree (X : V ⊕ Bool → R)
    (h : ∀ a, ringValue (algebraMap ℂ R) X (family (q.switched c) (gated L) a) = 0)
    (b : Bool) : X (.inr b) = algebraMap ℂ R (pin b : ℂ) :=
  (signs_forced q L c X q.first b).mp (h _)

end BoundaryDomains.Template
