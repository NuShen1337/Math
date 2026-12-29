import Statement.Inverse.Timetable.SegmentData

/-! # A finite alphabet and its integer cursors -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

inductive Aux
  | x | y | z | rate | mass | avg | power | total
  deriving DecidableEq

instance : Fintype Aux where
  elems := {.x,.y,.z,.rate,.mass,.avg,.power,.total}
  complete := by intro i; cases i <;> simp

inductive Action
  | pause | clear | incX | incY | incZ | halve | reset | take | post
  | shift | square | edge | question | certify
  deriving DecidableEq

structure Mark where
  beginRow : Bool
  endRow : Bool
  act : Action
  deriving DecidableEq

structure Cursor where
  x : ℕ
  y : ℕ
  z : ℕ
  halves : ℕ
  sample : List ℕ
  count : ℕ

def initial : Cursor := ⟨0,0,0,0,[],0⟩

def advance (c : Cursor) : Action → Cursor
  | .clear => {c with x := 0, y := 0, z := 0, halves := 0}
  | .incX => {c with x := c.x+1}
  | .incY => {c with y := c.y+1}
  | .incZ => {c with z := c.z+1}
  | .halve => {c with halves := c.halves+1}
  | .reset => {c with sample := []}
  | .take => {c with sample := c.x :: c.sample}
  | .post => {c with count := c.count+1}
  | _ => c

def observe (f : ℕ → Mark) (n : ℕ) : ℕ → Cursor
  | 0 => initial
  | j+1 => advance (observe f n j) (f (n+j)).act

end BoundaryDomains.Controller
