import Statement.Inverse.Programs.DivisionData
import Statement.Inverse.MixedMoments.MomentData

/-! # The finite rational star expression with two new unitary variables -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Program

variable {ι : Type*}

def writer (b : Bool) : Expr (ι ⊕ Bool) := .var (.inr b)

def orbitSum (h : Expr ι) : ℕ → Expr (ι ⊕ Bool)
  | 0 => .const 0
  | n+1 => .add (.mul (.mul (writer false) (orbitSum h n)) (.adj (writer false)))
    (rename Sum.inl h)

def test (N : ℕ) (t ε : ℚ) (h : Expr ι) : Expr (ι ⊕ Bool) :=
  .add (.add (.mul (.const ((N:ℚ)⁻¹)) (orbitSum h N)) (.const (-t)))
    (.mul (.const (-(ε/2))) (.add (writer true) (.adj (writer true))))

def extend {R : Type*} (X : ι → R) (W V : R) : ι ⊕ Bool → R :=
  Sum.elim X (fun b => if b then V else W)

end BoundaryDomains.Moment
