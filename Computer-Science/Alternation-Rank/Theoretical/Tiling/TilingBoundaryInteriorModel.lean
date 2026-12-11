import Theoretical.Tiling.TilingBoundaryModel

namespace NPOracle.GridTiling.Boundary

abbrev Interior (n : Nat) := { i : Fin n // Middle i }

variable {α : Type} {n : Nat}

/-- Rules on the cells strictly inside the four sides of a square. -/
structure InteriorValid (R : Rules α) (t : Interior n → Interior n → α) : Prop where
  row : ∀ i j k, j.val.val + 1 = k.val.val → R.horizontal (t i j) (t i k) = true
  column : ∀ i j k, i.val.val + 1 = j.val.val → R.vertical (t i k) (t j k) = true
  north : ∀ i j, i.val.val = 1 → R.firstRow (t i j) = true
  south : ∀ i j, i.val.val + 2 = n → R.lastRow (t i j) = true
  west : ∀ i j, j.val.val = 1 → R.firstColumn (t i j) = true
  east : ∀ i j, j.val.val + 2 = n → R.lastColumn (t i j) = true

inductive Position (n : Nat) where
  | first | last | middle (i : Interior n)

def position (i : Fin n) : Position n :=
  if h₀ : i.val = 0 then .first else
  if h₁ : i.val + 1 = n then .last else
    .middle ⟨i, Nat.pos_of_ne_zero h₀, Nat.lt_of_le_of_ne i.isLt h₁⟩

def framed (t : Interior n → Interior n → α) (i j : Fin n) : Tile α :=
  match position i, position j with
  | .first, .middle _ => .north
  | .last, .middle _ => .south
  | .middle _, .first => .west
  | .middle _, .last => .east
  | .middle a, .middle b => .interior (t a b)
  | _, _ => .corner

end NPOracle.GridTiling.Boundary
