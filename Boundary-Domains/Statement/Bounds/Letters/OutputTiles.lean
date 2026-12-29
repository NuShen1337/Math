import Statement.Bounds.Letters.EnergyTiles

/-! # Paired summands of the defect with neutral padding -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

abbrev Output (G : V → V → Prop) (b k n : ℕ) := Raw G b k ⊕ (Fin (n+1) × Bool)

def leg₁ {n : ℕ} : Output G b k n → Tile (Letter V b k)
  | .inl (e,i,_) => factor e i
  | .inr _ => none

def leg₂ {n : ℕ} : Output G b k n → Tile (Letter V b k)
  | .inl (e,_,j) => factor e j
  | .inr _ => none

def mark {n : ℕ} : Output G b k n → Bool
  | .inl (e,i,j) => negativeTag e i ^^ negativeTag e j
  | .inr (_,σ) => σ

def outputs (G : V → V → Prop) (b k n : ℕ) : Terms (Letter V b k) (Output G b k n) :=
  ⟨leg₁,leg₂,mark,.inr (0,false),rfl⟩

def listFor (G : V → V → Prop) (b k n : ℕ) := productSystem (outputs G b k n)

end BoundaryDomains.Bounds.Capacity
