import Theoretical.Foundations.FiniteTestPatterns.PinValue

/-! # Reading the active equation after solving the padded system -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W) (c : J → Option I)

open RankRing
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

theorem active_satisfied (X : V ⊕ Bool → R)
    (h : ∀ a, ringValue (algebraMap ℂ R) X (family (q.switched c) (gated L) a) = 0)
    (j : J) : ringValue (algebraMap ℂ R) (X ∘ Sum.inl) (requested q L c j) = 0 := by
  rw [requested]
  cases he : c j with
  | none => rw [ringValue,Rat.cast_zero,map_zero]
  | some i =>
    have hu := h (j,.inr i)
    rw [activated q L c X (signs_agree q L c X h),ite_eq_left he] at hu
    exact (ring_pull _ _ _).trans hu

end BoundaryDomains.Template
