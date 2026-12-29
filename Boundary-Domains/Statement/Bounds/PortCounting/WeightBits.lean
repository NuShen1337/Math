import Statement.Bounds.Sparse.WeightData
import Statement.Foundations.FiniteDecision.TermCode

/-! # Four binary weights and their off-diagonal multiplicities -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Polynomial FiniteTest

def weightWord (A : Matrix (Fin 2) (Fin 2) ℕ) : List Bool :=
  binary (A 0 0) ++ (binary (A 0 1) ++ (binary (A 1 0) ++ (binary (A 1 1) ++ [])))

def constantWeight (n : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun _ _ => 2^n

def multiplicities (A : Matrix (Fin 2) (Fin 2) ℕ) (i j : Fin 2) : ℕ :=
  if i = j then 0 else A i j

end BoundaryDomains.Bounds.Weighted
