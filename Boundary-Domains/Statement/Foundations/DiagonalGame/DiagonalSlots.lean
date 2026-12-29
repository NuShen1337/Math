import Statement.Foundations.Alternation.FoldData

/-! # Active diagonal slots and ordered losses for two response functions -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {A B : Fin N → Option V}

def active (A B : Fin N → Option V) : Finset (Fin N) :=
  univ.filter fun i => ∃ v, A i = some v ∧ B i = some v

def losses (G : SimpleGraph V) (A B : Fin N → Option V) : Finset (Fin N × Fin N) :=
  univ.filter fun ij => ij.1 ≠ ij.2 ∧ ∃ u v, A ij.1 = some u ∧ B ij.2 = some v ∧
    (u = v ∨ G.Adj u v)

def winners (G : SimpleGraph V) (A B : Fin N → Option V) : Finset (Fin N × Fin N) :=
  univ.filter fun ij => if ij.1 = ij.2 then ij.1 ∈ active A B else ij ∉ losses G A B

def probability (G : SimpleGraph V) (A B : Fin N → Option V) : ℝ :=
  (winners G A B).card / (N:ℝ)^2

def retained (G : SimpleGraph V) (A B : Fin N → Option V) : Finset (Fin N) :=
  active A B \ (losses G A B).image Prod.fst

end BoundaryDomains.Diagonal
