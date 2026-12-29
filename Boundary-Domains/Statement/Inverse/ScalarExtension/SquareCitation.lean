import Statement.Inverse.AverageOrders.MultiplierData

/-! # The number field theorem used in the rational construction -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

/-- Siegel (1921), Hauptsatz (Satz 1), p. 259. The proof there starts
with a nonzero totally positive element of a number field. -/
def SiegelFourSquares : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (a : K), a ≠ 0 →
    (∀ σ : K →ₐ[ℚ] ℝ, 0 < σ a) → ∃ u v w z : K, a = u^2 + v^2 + w^2 + z^2

def pricePolynomial (h : Fin 4 → ℚ[X]) : ℚ[X] :=
  X^2 * (1+(h 0)^2+(h 1)^2+(h 2)^2+(h 3)^2)-X

end BoundaryDomains.Factor
