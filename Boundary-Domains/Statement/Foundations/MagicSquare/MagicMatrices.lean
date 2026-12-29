import Statement.Foundations.MagicSquare.MagicData
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The nine Pauli observables and their spectral factors -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open scoped Kronecker

def X : Square 2 := !![0, 1; 1, 0]

def Y : Square 2 := !![0, -Complex.I; Complex.I, 0]

def Z : Square 2 := !![1, 0; 0, -1]

def qubits : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

def tensor (A B : Square 2) : Square 4 :=
  reindexAlgEquiv ℂ ℂ qubits (A ⊗ₖ B)

def board (p : Fin 3 × Fin 3) : Square 4 :=
  !![tensor X 1, tensor 1 X, tensor X X;
     tensor 1 Z, tensor Z 1, tensor Z Z;
     tensor X Z, tensor Z X, tensor Y Y] p.1 p.2

def observable (c : Context) (k : Fin 3) : Square 4 := board (cell c k)

def withSign {d : ℕ} (a : Bool) (A : Square d) : Square d :=
  if a then -A else A

def selectSign {d : ℕ} (A : Square d) (a : Bool) : Square d :=
  (2 : ℂ)⁻¹ • (1 + withSign a A)

def joint (c : Context) (a : Answer) : Square 4 :=
  selectSign (observable c 0) a.1 * selectSign (observable c 1) a.2

def spectralProduct (c : Context) (f : Fin 3 → Bool) : Square 4 :=
  selectSign (observable c 0) (f 0) * selectSign (observable c 1) (f 1) *
    selectSign (observable c 2) (f 2)

def table : Table Vertex 4 := fun v => joint v.1 v.2

def rows (s : Fin 6) : Table Vertex 4 :=
  fun v => if rowIndex v.1 = s then table v else 0

end BoundaryDomains.Magic
