import Statement.Inverse.Pullback.LengthData
import Statement.Inverse.Programs.DivisionData

/-! # Initial and consecutive tests for a finite controller -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

structure Local (V I J : Type) where
  pay : V
  first : I → Expr V
  step : J → Expr (Bool × V)

abbrev Code (V : Type) := V ⊕ (Bool × Bool) ⊕ Bool ⊕ Bool

abbrev Wire (V I J : Type) := I ⊕ J ⊕ (Bool × V) ⊕ Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool)

abbrev Charges (V I J : Type) (k : ℕ) :=
  Bool ⊕ Unit ⊕ Fin 40 ⊕ (Fin (k+4000) × Wire V I J)

def letter (v : V) : Code V := .inl v

def column (q i : Bool) : Code V := .inr (.inl (q,i))

def dial : Code V := .inr (.inr (.inl false))

def coin : Code V := .inr (.inr (.inl true))

def token (i : Bool) : Code V := .inr (.inr (.inr i))

def half [Algebra ℂ R] (X Y : R) := ((1/2:ℚ):ℂ) • (X+Y)

def joinPair [Algebra ℂ R] (X : Bool × V → R) (i : V) := half (X (false,i)) (X (true,i))

def split [Algebra ℂ R] (X : Code V → R) : Split R :=
  ⟨half (X dial) (star (X dial)),fun i => X (column false i),fun i => X (column true i)⟩

def combine (X Y : V → R) (i : Bool × V) := if i.1 then Y i.2 else X i.2

def trajectory [Algebra ℂ R] (X : Code V → R) (t : ℕ) (v : V) :=
  readAt (split X) t (X (letter v))

end BoundaryDomains.Controller
