import Statement.Inverse.Printer.PrintCode

/-! # The labels read from the word independently of any matrices -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

inductive Request
  | skip
  | shift (j : ℕ)
  | square (j : ℕ)
  | edge (j k : ℕ)
  | question (l : List ℕ)
  | certify (i j k h : ℕ)
  deriving DecidableEq

def see (c : Cursor) : Action → Request
  | .shift => .shift c.x
  | .square => .square c.x
  | .edge => .edge c.x c.y
  | .question => .question c.sample
  | .certify => .certify c.x c.y c.z c.halves
  | _ => .skip

def query (f : ℕ → Mark) (n j : ℕ) := see (observe f n j) (f (n+j)).act

structure Spelling (f : ℕ → Mark) (n l k : ℕ) (allowed : Request → Prop) : Prop where
  posted : (observe f n l).count=k
  exactRows : ∀ a, allowed a ↔ ∃ j ≤ l, query f n j=a ∧ a ≠ .skip

structure Printed (f : ℕ → Mark) (T : ℕ → ℕ) : Prop where
  inc : StrictMono T
  start : ∀ i, (f (Controller.start T i)).beginRow=true
  next : ∀ i j, 0 < j → j ≤ duration T i → (f (Controller.start T i+j)).beginRow=false
  before : ∀ i j, j < duration T i → (f (Controller.start T i+j)).endRow=false
  last : ∀ i, (f (T i)).endRow=true

def output [DecidableEq K] (C : Machine Q K) (a : Q × Bool → Mark) (t : ℕ) := a (C.line t)

end BoundaryDomains.Controller
