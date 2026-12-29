import Statement.Bounds.Calibration.TriangleData

/-! # Tests for all products and for the two columns of interest -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

def rules (S : ProductList L J) : Script (Option J) L (Check S) where
  root := origin S
  branch := branches S
  clear := by
    rintro (t|(_|_))
    · simp [origin,branches,t.property.1,t.property.2.2.1]
    · simp [origin,branches]
    · rfl
  extra := additional S

def layout (S : ProductList L J) := diagram (rules S)

abbrev Network (S : ProductList L J) :=
  Node (Option J) (Port (Option J) L) (Check S)

def leftNode (S : ProductList L J) : Network S := test (.inr false)

def rightNode (S : ProductList L J) : Network S := test (.inr true)

def uniform (I : Type) (X : Table L s) : Meters I L s :=
  fun _ => X

end BoundaryDomains.Bounds.Panels
