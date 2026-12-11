import Theoretical.Tiling.TilingTapeRowModel
import Theoretical.Tiling.TilingTapeWindowModel

namespace NPOracle.GridTiling.TapeMachine

open TapeRow (HeadPosition headPosition WellFormed)
open TapeWindow (Window atCell)

inductive Direction where
  | left | stay | right
  deriving DecidableEq

structure Instruction (Q S : Type) where
  write : S
  control : Q
  direction : Direction
  deriving DecidableEq

structure Config (Q S : Type) (n : Nat) where
  tape : Fin (n + 1) → S
  control : Q
  head : Fin (n + 1)

abbrev Cell (Q S : Type) := S × HeadPosition (Q × Instruction Q S)
abbrev Transition (Q S : Type) := Q → S → Instruction Q S → Prop

variable {Q S : Type} {n : Nat}

def moves (d : Direction) (old next : Fin (n + 1)) : Prop :=
  match d with
  | .left => next.val + 1 = old.val
  | .stay => old = next
  | .right => old.val + 1 = next.val

def Config.advance (c : Config Q S n) (action : Instruction Q S) (next : Fin (n + 1)) : Config Q S n :=
  ⟨fun i => if i = c.head then action.write else c.tape i, action.control, next⟩

def step (allowed : Transition Q S) (c next : Config Q S n) : Prop :=
  ∃ action, allowed c.control (c.tape c.head) action ∧ moves action.direction c.head next.head ∧
    c.advance action next.head = next

def Config.annotated (c : Config Q S n) (action : Instruction Q S) (i : Fin (n + 1)) : Cell Q S :=
  (c.tape i, headPosition c.head (c.control, action) i)

def Config.projected (c : Config Q S n) (i : Fin (n + 1)) : S × Option Q :=
  (c.tape i, if i = c.head then some c.control else none)

def headInfo : HeadPosition (Q × Instruction Q S) → Option (Q × Instruction Q S)
  | .head h => some h
  | _ => none

def project (cell : Cell Q S) : S × Option Q :=
  (cell.1, (headInfo cell.2).map Prod.fst)

def arrival (direction : Direction) (cell : Cell Q S) : Option Q :=
  (headInfo cell.2).bind fun (_, action) =>
    if action.direction = direction then some action.control else none

/-- Read, write and move using the single transition selected at the head.
The neighboring cells read that same selection from their overlapping windows. -/
def emit (w : Window (Cell Q S)) : S × Option Q :=
  match headInfo w.center.2 with
  | some (_, action) =>
    (action.write, if action.direction = .stay then some action.control else none)
  | none =>
    (w.center.1, (w.left.bind (arrival .right)).or (w.right.bind (arrival .left)))

def fitsWindow (w : Window (Cell Q S)) (direction : Direction) : Prop :=
  match direction with
  | .left => w.left.isSome = true
  | .stay => True
  | .right => w.right.isSome = true

def legalWindow (allowed : Transition Q S) (w : Window (Cell Q S)) : Prop :=
  ∀ q action, headInfo w.center.2 = some (q, action) →
    allowed q w.center.1 action ∧ fitsWindow w action.direction

def rowRule (allowed : Transition Q S) : TapeWindow.LocalRule (Cell Q S) :=
  fun w next => legalWindow allowed w ∧ emit w = project next

def singleHead (row : Fin (n + 1) → Cell Q S) : Prop :=
  WellFormed (fun i => (row i).2)

end NPOracle.GridTiling.TapeMachine
