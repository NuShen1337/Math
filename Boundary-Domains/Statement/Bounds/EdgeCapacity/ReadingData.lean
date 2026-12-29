import Statement.Bounds.EdgeCapacity.VisibleData
import Statement.Bounds.Letters.OutputTiles

/-! # The chosen square length and the actual graph for a capacity test -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

structure Setup [Fintype V] (G : V → V → Prop) (b k n t : ℕ) : Prop where
  size : Fintype.card (Output G b k n) = t
  square : ∃ r : ℕ, t = r^2 ∧ 16*k+5 < r

def Measured [Fintype V] (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) (M : Square d) : Prop :=
  Visible F (listFor G b k n) p t k M

end BoundaryDomains.Bounds.Capacity
