import Statement.Inverse.ClockProgram.NewLocalData

/-! # Rational carries around a cycle of repeated sites -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

def fraction (w : ℚ) (i : Fin k) : ℚ := Int.fract (i.val*w)

def dropBit (w : ℚ) (i : Fin k) : ℚ := if 1 ≤ fraction w i+w then 1 else 0

def weights (d : ℕ) (a : Fin k → ℚ) : Square (d*k) :=
  Matrix.diagonal (fun i => (a (finProdFinEquiv.symm i).2:ℂ))

def mark (a : Fin k → ℚ) (X : Square d) := weights d a * amplify k X

end BoundaryDomains.Controller
