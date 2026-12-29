import Statement.Inverse.CommonKernel.JointLayout
import Statement.Inverse.CommonKernel.JointPrefix

/-! # Orthonormal coordinates and transport through a reader -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J]

structure Columns (L : J → Expr V) (D d : ℕ) where
  col : Location L → Block ℂ D d
  norm : ∀ i, (col i)ᴴ * col i = 1
  pair : ∀ i j, i ≠ j → (col i)ᴴ * col j = 0
  total : ∑ i, col i * (col i)ᴴ = 1

variable (C : Columns L D d)

def Columns.axis (i : Location L) := C.col i * (C.col i)ᴴ

def Columns.bridge (i j : Location L) (A : Square d) := C.col j * A * (C.col i)ᴴ

def Columns.transport (i j : Location L) := C.bridge i j 1

def Columns.atPlace (T : Square D) (a : Place L) := (C.col (pos a))ᴴ * T

def Columns.lift (X : Table V d) : Block ℂ D d :=
  ∑ a : Place L, C.col (pos a) * runWord X a

end BoundaryDomains.Common
