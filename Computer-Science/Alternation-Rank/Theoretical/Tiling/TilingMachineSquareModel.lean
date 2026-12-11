import Theoretical.Tiling.TilingMachineTableauModel
import Theoretical.Tiling.TilingBoundaryInteriorModel

namespace NPOracle.GridTiling.TapeMachine

open TapeRow (HeadPosition neighboring)
open TapeWindow (Window)

variable {Q S : Type}

instance : Fintype Direction := Fintype.ofList [.left, .stay, .right]
  (by intro dir; cases dir <;> simp)

instance [Fintype Q] [Fintype S] : Fintype (Instruction Q S) :=
  Fintype.ofEquiv (S × Q × Direction)
    ⟨fun (s, q, d) => ⟨s, q, d⟩, fun a => (a.write, a.control, a.direction),
      fun _ => rfl, fun _ => rfl⟩

instance {A : Type} [Fintype A] : Fintype (Window A) :=
  Fintype.ofEquiv (Option A × A × Option A)
    ⟨fun (left, center, right) => ⟨left, center, right⟩, fun w => (w.left, w.center, w.right),
      fun _ => rfl, fun _ => rfl⟩

abbrev CellTest (Q S : Type) := S × Option Q → Bool

def boundaryRules [DecidableEq Q] [DecidableEq S]
    (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S) :
    Boundary.Rules (Window (Cell Q S)) where
  horizontal a b :=
    decide (a.right = some b.center ∧ b.left = some a.center) &&
      neighboring a.center.2 b.center.2
  vertical a b :=
    (match headInfo a.center.2 with
      | none => true
      | some (q, action) => allowed q a.center.1 action &&
        match action.direction with
        | .left => a.left.isSome
        | .stay => true
        | .right => a.right.isSome) &&
      decide (emit a = project b.center)
  firstColumn a := decide (a.left = none ∧ a.center.2 ≠ .after)
  lastColumn a := decide (a.right = none ∧ a.center.2 ≠ .before)
  firstRow a := initial (project a.center)
  lastRow a := accepting (project a.center)

def squareCell (n : Nat) : Fin (n + 1) ≃ Boundary.Interior (n + 3) where
  toFun i := ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by have := i.isLt; dsimp [Boundary.Middle]; omega⟩
  invFun i := ⟨i.val.val - 1, by have := i.property.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have := i.property.1
    change i.val.val - 1 + 1 = i.val.val
    omega

def pullSquare {n : Nat} (inner : Boundary.Interior (n + 3) → Boundary.Interior (n + 3) → Window (Cell Q S)) :
    Tiles Q S n n := fun t i => inner (squareCell n t) (squareCell n i)

def pushSquare {n : Nat} (tiles : Tiles Q S n n) :
    Boundary.Interior (n + 3) → Boundary.Interior (n + 3) → Window (Cell Q S) :=
  fun t i => tiles ((squareCell n).symm t) ((squareCell n).symm i)

abbrev MachineTile (Q S : Type) := Boundary.Tile (Window (Cell Q S))

/-- Encode the rules of a fixed finite machine as two Boolean adjacency
tables and a fixed corner tile. Only the side length depends on `n`. -/
def squareInput [DecidableEq Q] [DecidableEq S] [Fintype Q] [Fintype S]
    (allowed : Q → S → Instruction Q S → Bool) (initial accepting : CellTest Q S)
    (code : MachineTile Q S ≃ Fin (Fintype.card (MachineTile Q S))) (n : Nat) : TilingInput :=
  Boundary.input (boundaryRules allowed initial accepting) (n + 3) code

end NPOracle.GridTiling.TapeMachine
