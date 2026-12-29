import Statement.Bounds.Letters.MomentData

/-! # Four summands per pair of means, with cancelling terms for unused places -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

abbrev TestKey (G : V → V → Prop) (b k : ℕ) :=
  (Fin k × Fin k) ⊕ (Edge G × Slot b k × Slot b k)

abbrev Tag (V : Type) (b : ℕ) := Option (V × Fin b) × Bool × Bool

def testValue [Fintype V] (Z : Cells V b k s) : TestKey G b k → Square s
  | .inl (h,l) => residue Z h l
  | .inr (e,i,j) => cross Z e i j

def factor : TestKey G b k → Tag V b → Tile (Letter V b k)
  | .inl (h,l), (some (i,j),a,c) => some ((i,(j,h),a),(i,(j,l),c))
  | .inr (e,i,j), (none,a,c) => some ((e.val.1,i,a),(e.val.2,j,c))
  | _, _ => none

def negativeTag : TestKey G b k → Tag V b → Bool
  | .inl (h,l), (none,a,_) => if h = l then true else a
  | .inr _, (some _,a,_) => a
  | _, _ => false

def piece (D : Table (Letter V b k) s) (e : TestKey G b k) (i : Tag V b) :=
  Reader.flip (negativeTag e i) (tileVal D (factor e i))

abbrev Raw (G : V → V → Prop) (b k : ℕ) := TestKey G b k × Tag V b × Tag V b

end BoundaryDomains.Bounds.Capacity
