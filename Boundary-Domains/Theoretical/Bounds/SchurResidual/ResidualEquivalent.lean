import Statement.Bounds.SchurResidual.IntegerInput
import Theoretical.Foundations.FiniteTestRational.NormSigns

/-! # The Schur decision gives the same answer as the integral trace recurrence -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem present_image (P : IntBlock d) : pack (present P) = scalarMap P := by
  apply Matrix.ext
  intro i j
  change (((P i j).re:ℚ):ℂ) + (((P i j).im:ℚ):ℂ) * Complex.I =
    GaussianInt.toComplex (P i j)
  rw [GaussianInt.toComplex_def']
  push_cast
  rfl

theorem present_hermitian (P : IntBlock d) (n : ℕ) :
    (pack (present (FiniteTest.residual P n))).IsHermitian := by
  rw [present_image]
  exact residual_hermitian P n

end BoundaryDomains.Bounds.Schur
