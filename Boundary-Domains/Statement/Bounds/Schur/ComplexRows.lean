import Statement.Bounds.Schur.PivotData
import Mathlib.Analysis.Matrix.Order

/-! # Complex interpretation and quadratic form for the rational arrays -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

def pack (M : Data V) : Matrix V V ℂ :=
  Matrix.of fun i j => (M.1 i j : ℂ) + (M.2 i j : ℂ) * Complex.I

def quad [Fintype V] (H : Matrix V V ℂ) (x : V → ℂ) : ℝ :=
  (star x ⬝ᵥ H *ᵥ x).re

end BoundaryDomains.Bounds.Schur
