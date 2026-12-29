import Statement.Inverse.ClockProgram.RegisterFacts

/-! # A finite control with increment and guarded decrement -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

inductive Motion
  | keep | inc | dec

abbrev State (Q K : Type) := Q × (K → ℕ)

structure Machine (Q K : Type) where
  entry : Q
  ask : Q → K
  target : Q × Bool → Q
  motion : Q × Bool → Motion

def Motion.perform : Motion → ℕ → ℕ
  | .keep, n => n
  | .inc, n => n+1
  | .dec, n => n-1

def Motion.factor (b : Bool) : Motion → ℚ
  | .keep => 1
  | .inc => 1/2
  | .dec => if b then 1 else 2

def dyad (n : ℕ) := (1/2:ℚ)^n

def bit (n : ℕ) : Bool := decide (n=0)

def Machine.active (C : Machine Q K) (v : State Q K) : Q × Bool :=
  (v.1,bit (v.2 (C.ask v.1)))

variable [DecidableEq K]

def Machine.step (C : Machine Q K) (v : State Q K) : State Q K :=
  let b := C.active v
  (C.target b,fun i => if i=C.ask v.1 then (C.motion b).perform (v.2 i) else v.2 i)

def Machine.state (C : Machine Q K) : ℕ → State Q K
  | 0 => (C.entry,fun _ => 0)
  | n+1 => C.step (C.state n)

def Machine.line (C : Machine Q K) (n : ℕ) := C.active (C.state n)

end BoundaryDomains.Controller
