import Statement.Inverse.ScalarExtension.SquareCitation

/-! # Normalization on the zero eigenspace -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d : ℕ} {A M : Square d} {f : Fin 4 → ℚ[X]} {t : ℝ}

def fourSum (f : Fin 4 → ℚ[X]) : ℚ[X] :=
  (f 0)^2 + (f 1)^2 + (f 2)^2 + (f 3)^2

def onRange (f : Fin 4 → ℚ[X]) (i : Fin 4) : ℚ[X] := (f i * (1 + fourSum f)) * X

def gramRatio (h : M.IsHermitian) : Square d :=
  Unitary.conjStarAlgAut ℂ (Square d) h.eigenvectorUnitary
    (diagonal fun i => (((1-h.eigenvalues i) / h.eigenvalues i : ℝ):ℂ))

end BoundaryDomains.Factor
