import Statement.Inverse.Shortening.GateData
import Statement.Inverse.Compiler.AxisData

/-! # Separating a word sign from its directed letters -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

def source : Atom V → Option V
  | .one => none
  | .var v | .rev v => some v
  | .neg a => source a

def reverse : Atom V → Bool
  | .one | .var _ => false
  | .rev _ => true
  | .neg a => reverse a

def negative : Atom V → Bool
  | .one | .var _ | .rev _ => false
  | .neg a => !negative a

def bare (X : Table V m) (a : Atom V) : Square m :=
  match source a with
  | none => 1
  | some v => if reverse a then (X v)ᴴ else X v

def parity : List (Atom V) → Bool
  | [] => false
  | a :: l => negative a ^^ parity l

def product (X : Table V m) (w : List (Atom V)) : Square m := (w.map (bare X)).prod

def signedProduct (X : Table V m) (w : List (Atom V)) : Square m :=
  (w.map fun a => a.read X).prod

end BoundaryDomains.Compiler
