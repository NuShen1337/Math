import Statement.Inverse.Construction.BoundedData
import Statement.Inverse.Amplification.MatrixTrace

/-! # Finite blocks at order kn -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

abbrev Panel (k : ℕ) := Matrix (Fin k) (Fin k) SeqMat

def flatten (k n : ℕ) : Matrix (Fin k) (Fin k) (Square n) ≃+* Square (k*n) :=
  (Matrix.compRingEquiv (Fin k) (Fin n) ℂ).trans
    (Matrix.reindexRingEquiv ℂ finProdFinEquiv)

def slot (i : Fin k) (n : ℕ) : Block ℂ (k*n) n :=
  Matrix.of fun a b => if a = finProdFinEquiv (i,b) then 1 else 0

def level (n : ℕ) : SeqMat →+* Square n where
  toFun A := A.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def atSize (k n : ℕ) : Panel k →+* Square (k*n) :=
  (flatten k n).toRingHom.comp (level n).mapMatrix

end BoundaryDomains.Tracial.Blocks
