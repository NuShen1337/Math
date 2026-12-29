import Statement.Inverse.Processor.RunTerms

/-! # A bound computed from the finite collection of instruction trees -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

def Op.burden [Fintype V] (o : Op V) :=
  expense o.test + expense o.give + ∑ i, expense (o.change i)

def pace [Fintype Q] [Fintype V] (a : Q × Bool → Op V) : ℕ :=
  8 + ∑ b, (a b).burden

def engine [DecidableEq Q] [DecidableEq K] (C : Machine Q K) (a : Q × Bool → Op V) :=
  panel C (decoder a) none

def speed [DecidableEq Q] [DecidableEq K] [Fintype Q] [Fintype K] [Fintype V]
    (C : Machine Q K) (a : Q × Bool → Op V) : ℕ :=
  64 + (4 * sizeCode C (decoder a) none) * 65 * pace a ^ 2

end BoundaryDomains.Controller
