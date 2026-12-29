import Statement.Inverse.Paths.PathData
import Statement.Inverse.Paths.SignsData

/-! # The unscaled trajectory and sign columns -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

def place {I : Type} (e : I → Axis) (Y : I → Square m) (a : Axis) : Square m :=
  if h : ∃ i, e i = a then Y h.choose else 0

def Row.suffix (p : Row V) (X : Table V m) : Option (Step p) → Square m
  | none => 1
  | some x => product X ((p.word x.1).drop x.2.val)

def Row.trail (p : Row V) (X : Table V m) : Axis → Square m :=
  place p.rooted (p.suffix X)

def Row.minus (p : Row V) (a : Fin p.terms) := parity (p.word a)

def Row.signs (p : Row V) (m : ℕ) : Axis → Square m :=
  place p.out (fun a => Reader.flip (p.minus a) (1 : Square m))

def Row.value (p : Row V) (X : Table V m) := ∑ a, signedProduct X (p.word a)

def Row.trailCol (p : Row V) (Z : Axes d m) (X : Table V m) :=
  normalized p.path.card (stack Z (p.trail X))

def Row.signCol (p : Row V) (Z : Axes d m) :=
  normalized p.ends.card (stack Z (p.signs m))

end BoundaryDomains.Compiler
