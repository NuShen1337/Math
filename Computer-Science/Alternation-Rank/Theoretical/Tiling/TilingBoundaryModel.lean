import Theoretical.Tiling.TilingInputModel

namespace NPOracle.GridTiling.Boundary

inductive Tile (α : Type) where
  | corner | north | south | west | east | interior (a : α)
  deriving DecidableEq, Fintype

/-- Interior adjacency and the four tests on the cells touching the border.
These tests leave the boundary-to-boundary entries of the table fixed. -/
structure Rules (α : Type) where
  horizontal : α → α → Bool
  vertical : α → α → Bool
  firstColumn : α → Bool
  lastColumn : α → Bool
  firstRow : α → Bool
  lastRow : α → Bool

variable {α : Type}

def horizontal (R : Rules α) : Tile α → Tile α → Bool
  | .corner, .north | .corner, .south | .north, .corner | .south, .corner
  | .north, .north | .south, .south => true
  | .west, .interior b => R.firstColumn b
  | .interior a, .east => R.lastColumn a
  | .interior a, .interior b => R.horizontal a b
  | _, _ => false

def vertical (R : Rules α) : Tile α → Tile α → Bool
  | .corner, .west | .corner, .east | .west, .corner | .east, .corner
  | .west, .west | .east, .east => true
  | .north, .interior b => R.firstRow b
  | .interior a, .south => R.lastRow a
  | .interior a, .interior b => R.vertical a b
  | _, _ => false

structure Valid {n : Nat} (R : Rules α) (t : Fin n → Fin n → Tile α) : Prop where
  corners : ∀ i j, (i.val = 0 ∨ i.val + 1 = n) → (j.val = 0 ∨ j.val + 1 = n) → t i j = .corner
  row : ∀ i j k, j.val + 1 = k.val → horizontal R (t i j) (t i k) = true
  column : ∀ i j k, i.val + 1 = j.val → vertical R (t i k) (t j k) = true

def Middle {n : Nat} (i : Fin n) : Prop := 0 < i.val ∧ i.val + 1 < n

def input [Fintype α] (R : Rules α) (n : Nat)
    (code : Tile α ≃ Fin (Fintype.card (Tile α))) : TilingInput where
  tiles := Fintype.card (Tile α)
  side := n
  corner := code .corner
  horizontal i j := horizontal R (code.symm i) (code.symm j)
  vertical i j := vertical R (code.symm i) (code.symm j)

end NPOracle.GridTiling.Boundary
