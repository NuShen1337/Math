import Statement.Bounds.Letters.LetterData

/-! # Signed pairs and the two independent letters at each cell -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

structure Terms (H O : Type) where
  fst : O → Tile H
  snd : O → Tile H
  sign : O → Bool
  pivot : O
  positive : sign pivot = false

def productSystem (A : Terms H O) : ProductList (Symbol H) O where
  id := symbolUnit
  laws := chart
  letter i := pair (A.fst i) (A.snd i)
  sign := A.sign
  pivot := A.pivot
  positive := A.positive

abbrev Letter (V : Type) (b k : ℕ) := V × Slot b k × Bool

def cells (D : Table (Letter V b k) s) : Cells V b k s :=
  fun i j => (2 : ℂ)⁻¹ • (D (i,j,false) + D (i,j,true))

end BoundaryDomains.Bounds.Capacity
