import Theoretical.Tiling.TilingBoundaryInteriorModel

namespace NPOracle.GridTiling.Boundary

variable {A B : Type} {n : Nat}

abbrev Track (A : Type) (n : Nat) := Interior n → Interior n → A

def interiorRev (i : Interior n) : Interior n :=
  ⟨i.val.rev, by
    have earlier := i.property.1
    have later := i.property.2
    have bound := i.val.isLt
    constructor <;> rw [Fin.val_rev] <;> omega⟩

def withoutEndpoints (R : Rules A) : Rules A :=
  { R with firstRow := fun _ => true, lastRow := fun _ => true }

/-- Run the first track down the board and the second track up. The two
tracks share only the top and bottom conditions. -/
def twoTrackRules (first : Rules A) (second : Rules B) (top bottom : A → B → Bool) : Rules (A × B) where
  horizontal a b := first.horizontal a.1 b.1 && second.horizontal a.2 b.2
  vertical a b := first.vertical a.1 b.1 && second.vertical b.2 a.2
  firstColumn a := first.firstColumn a.1 && second.firstColumn a.2
  lastColumn a := first.lastColumn a.1 && second.lastColumn a.2
  firstRow a := top a.1 a.2
  lastRow a := bottom a.1 a.2

def joinTracks (down : Track A n) (up : Track B n) : Track (A × B) n :=
  fun t i => (down t i, up (interiorRev t) i)

structure OppositeTracks (first : Rules A) (second : Rules B) (top bottom : A → B → Bool)
    (down : Track A n) (up : Track B n) : Prop where
  forward : InteriorValid (withoutEndpoints first) down
  backward : InteriorValid (withoutEndpoints second) up
  top : ∀ t i, t.val.val = 1 → top (down t i) (up (interiorRev t) i) = true
  bottom : ∀ t i, t.val.val + 2 = n → bottom (down t i) (up (interiorRev t) i) = true

end NPOracle.GridTiling.Boundary
