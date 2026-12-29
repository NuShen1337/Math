import Statement.Bounds.Calibration.AlgebraData
import Statement.Bounds.KernelPacking.CapacityData

/-! # Unitary products of degree at most four in a finite alphabet -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

abbrev Tile (H : Type) := Option (H × H)

abbrev Symbol (H : Type) := Option (H × Bool) ⊕ Tile H ⊕ (Tile H × Tile H)

def symbolUnit : Symbol H := .inl none

def literal (i : H) (σ : Bool) : Symbol H := .inl (some (i,σ))

def tile (a : Tile H) : Symbol H := .inr (.inl a)

def pair (a b : Tile H) : Symbol H := .inr (.inr (a,b))

def revTile (a : Tile H) : Tile H := a.map Prod.swap

def tileLeft : Tile H → Symbol H
  | none => symbolUnit
  | some (x,_) => literal x true

def tileRight : Tile H → Symbol H
  | none => symbolUnit
  | some (_,y) => literal y false

def chart (a b c : Symbol H) : Prop :=
  (∃ i, a = literal i true ∧ b = literal i false ∧ c = symbolUnit) ∨
  (∃ p, a = tileLeft p ∧ b = tileRight p ∧ c = tile p) ∨
  (∃ p q, a = tile (revTile p) ∧ b = tile q ∧ c = pair p q)

def tileVal (D : Table H s) : Tile H → Square s
  | none => 1
  | some (x,y) => (D x)ᴴ * D y

def evaluate (D : Table H s) : Table (Symbol H) s
  | .inl none => 1
  | .inl (some (x,false)) => D x
  | .inl (some (x,true)) => (D x)ᴴ
  | .inr (.inl a) => tileVal D a
  | .inr (.inr (a,b)) => (tileVal D a)ᴴ * tileVal D b

def plain (D : Table (Symbol H) s) : Table H s := fun i => D (literal i false)

end BoundaryDomains.Bounds.Capacity
