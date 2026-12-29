import Statement.Inverse.MixedMoments.MomentTest

/-! # A rational imaginary-part expression and the relations on the central variable -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Program

variable {ι : Type*}

def imaginary (h : Expr ι) : Expr (Option ι) :=
  .mul (.mul (.const (-1/2)) (.var none))
    (.add (rename some h) (.mul (.const (-1)) (.adj (rename some h))))

def centralTests (N : ℕ) (t ε : ℚ) (h : Expr ι) :
    Unit ⊕ Unit ⊕ (Option ι ⊕ Bool) → Expr (Option ι ⊕ Bool)
  | .inl _ => test N t ε (imaginary h)
  | .inr (.inl _) => .add (.mul (.var (.inl none)) (.var (.inl none))) (.const 1)
  | .inr (.inr i) => .add (.mul (.var (.inl none)) (.var i))
      (.mul (.const (-1)) (.mul (.var i) (.var (.inl none))))

end BoundaryDomains.Moment
