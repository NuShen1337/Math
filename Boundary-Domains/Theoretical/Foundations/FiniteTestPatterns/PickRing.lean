import Theoretical.Foundations.FiniteTestPatterns.PinValue

/-! # Extending an assignment by the prescribed signs -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W) (c : J → Option I)

open RankRing
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

theorem activate_all (X : V ⊕ Bool → R)
    (hs : ∀ b, X (.inr b) = algebraMap ℂ R (pin b : ℂ))
    (h : ∀ j, ringValue (algebraMap ℂ R) (X ∘ Sum.inl) (requested q L c j) = 0)
    (a : J × (Bool ⊕ I)) :
    ringValue (algebraMap ℂ R) X (family (q.switched c) (gated L) a) = 0 := by
  rcases a with ⟨j,b|i⟩
  · exact (signs_forced q L c X j b).mpr (hs b)
  · rw [activated q L c X hs]
    split
    · rename_i he
      have hu := h j
      rw [requested,he] at hu
      exact (ring_pull _ _ _).symm.trans hu
    · rfl

end BoundaryDomains.Template
