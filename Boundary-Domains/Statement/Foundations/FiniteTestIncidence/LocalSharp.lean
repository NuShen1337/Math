import Statement.Foundations.FiniteTestIncidence.LocalControl

/-! # Numbering all labels of a local template -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

abbrev Address := SingleControl r ⊕ (I × Axis)

def localName : Address r → NamedSharp r
  | .inl a => .inl (singleOccurrence r a)
  | .inr (i,_) => .inr i

variable [Fintype J] [Fintype I]

def location (w : Fin (primaryWeight (J × I))) : Address r → GlobalGraph (batch q r)
  | .inl a => .inl (w,liftSingle q r j a)
  | .inr (i,b) => .inr ((j,i),b)

end BoundaryDomains.Template
