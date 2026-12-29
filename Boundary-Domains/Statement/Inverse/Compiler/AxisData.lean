import Statement.Foundations.Reader.ReaderData

/-! # Coordinates in an eleven-axis frame -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}

abbrev Axis := Fin 11

abbrev Axes (d m : ℕ) := Axis → Block ℂ d m

def plane (A : Block ℂ d m) := A*Aᴴ

def spaces (Z : Axes d m) : Table Axis d := fun i => plane (Z i)

structure Orthogonal (Z : Axes d m) : Prop where
  gram : ∀ i j, (Z i)ᴴ * Z j = if i = j then 1 else 0

def standard (m : ℕ) (i : Axis) : Block ℂ (11*m) m :=
  Matrix.of fun a b => if a = finProdFinEquiv (i,b) then 1 else 0

def axisMap (Z : Axes d m) (i j : Axis) (U : Square m) :=
  Z j * U * (Z i)ᴴ

def axisGraph (Z : Axes d m) (i j : Axis) (U : Square m) (s : Bool) :=
  graph (spaces Z i) (spaces Z j) (axisMap Z i j U) s

def stack (Z : Axes d m) (X : Axis → Block ℂ m n) : Block ℂ d n :=
  ∑ i, Z i * X i

def coord (Z : Axes d m) (X : Block ℂ d n) (i : Axis) := (Z i)ᴴ * X

def normalized (n : ℕ) (A : Block ℂ d m) := (Real.sqrt n : ℂ)⁻¹ • A

end BoundaryDomains.Compiler
