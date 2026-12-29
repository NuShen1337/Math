import Statement.Inverse.Programs.ProgramData
import Mathlib.Data.Matrix.Composition

/-! # Flattening a finite matrix of matrix coefficients -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

abbrev Grid (I J : Type) (d : ℕ) := Matrix I J (Square d)

def flat (A : Grid I J d) : Matrix (I × Fin d) (J × Fin d) ℂ :=
  Matrix.comp I J (Fin d) (Fin d) ℂ A

def axis [DecidableEq I] (d : ℕ) (i : I) : Matrix (I × Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => if a.1=i then (1 : Square d) a.2 b else 0

def entryCost [Fintype I] [Fintype J] (A : Grid I J d) : ℕ :=
  ∑ i, ∑ j, (A i j).rank

def copies (k : ℕ) [Zero R] (A : Matrix I J R) :
    Matrix (I × Fin k) (J × Fin k) R :=
  blockDiagonal fun _ => A

end BoundaryDomains.RankRing
