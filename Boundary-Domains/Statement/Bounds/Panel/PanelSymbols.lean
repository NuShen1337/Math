import Statement.Bounds.Calibration.Commands

/-! # The two distinguished unnormalized columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

abbrev Stage (J : Type) := Option (Option J)

def leftCol [Fintype J] (S : ProductList L J) (Z : Stage J → Block ℂ d s)
    (X : Table L s) := pack Z (shape (rules S) (uniform (Option J) X) (.inr false))

def rightCol [Fintype J] (S : ProductList L J) (Z : Stage J → Block ℂ d s)
    (X : Table L s) := pack Z (shape (rules S) (uniform (Option J) X) (.inr true))

end BoundaryDomains.Bounds.Panels
