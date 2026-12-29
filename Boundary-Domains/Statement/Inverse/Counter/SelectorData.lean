import Statement.Inverse.Counter.ControlData

/-! # The polynomials implementing a single branch -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

abbrev Signal (Q K V : Type) := Expr (Bool × Panel Q K V)

def now (v : Panel Q K V) : Signal Q K V := .var (false,v)

def other (e : Expr V) := difference (.const 1) e

def onBit (b : Bool) (i : K) : Signal Q K V :=
  if b then now (flag i) else other (now (flag i))

def selector (C : Machine Q K) (b : Q × Bool) : Signal Q K V :=
  .mul (now (register (.inl b.1))) (onBit b.2 (C.ask b.1))

def checkBit : Bool × K → Signal Q K V
  | (false,i) => .mul (now (flag i)) (other (now (register (.inr i))))
  | (true,i) => .mul (other (now (flag i)))
      (difference (.mul (other (now (register (.inr i)))) (now (slack i))) (.const (1/2)))

def memPair (i : Bool × V) : Bool × Panel Q K V := (i.1,storeAt i.2)

def ports (X : Panel Q K V → R) (i : V) := X (storeAt i)

def memory (Z : ℕ → Panel Q K V → R) (t : ℕ) := ports (Z t)

end BoundaryDomains.Controller
