import Statement.Foundations.Experiments.Model
import Mathlib.Analysis.Matrix.Order

/-! # Eigenvalue indices in increasing order -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ}

/-- Convert the labels of a diagonalization to increasing order. -/
def index (d : ℕ) : Equiv.Perm (Fin d) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm.trans
    ((finCongr (Fintype.card_fin d)).trans Fin.revPerm)

def values {A : Square d} (h : A.IsHermitian) (i : Fin d) : ℝ :=
  h.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm i.rev)

/-- A common convention for the labels lets us compare two differently
oriented eigenbases. The sequence a need not be monotone here. -/
def form (U : unitary (Square d)) (a : Fin d → ℝ) : Square d :=
  conjStarAlgAut ℂ (Square d) U (diagonal fun i => (a (index d i) : ℂ))

def band (U : unitary (Square d)) (S : Finset (Fin d)) : Square d :=
  form U (fun i => if i ∈ S then 1 else 0)

end BoundaryDomains.Ordered
