import Statement.Foundations.FiniteTestPatterns.PatternLaws

/-! # A control port is identified with the sign chosen for its equation -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

def Switched.sign (i : Option I) : Bool ⊕ I → Bool
  | .inl b => b
  | .inr j => decide (i = some j)

def Stencil.switched (q : Stencil V J W) (c : J → Option I) :
    Stencil (V ⊕ Bool) J (Switched W I) where
  first := q.first
  wire j := Sum.map (q.wire j) (Switched.sign (c j))
  cover := by
    rintro (v|b)
    · obtain ⟨j,w,rfl⟩ := q.cover v
      exact ⟨j,.inl w,rfl⟩
    · exact ⟨q.first,.inr (.inl b),rfl⟩

end BoundaryDomains.Template
