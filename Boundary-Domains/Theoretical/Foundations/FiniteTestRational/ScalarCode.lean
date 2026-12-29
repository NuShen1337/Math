import Statement.Foundations.FiniteTestRational.IntegerResidual

/-! # Entrywise extension from Gaussian integers to complex matrices -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (M N : IntBlock d)

theorem scalarMap_mul : scalarMap (M*N) = scalarMap M * scalarMap N :=
  Matrix.map_mul

theorem scalarMap_star : scalarMap Mᴴ = (scalarMap M)ᴴ := by
  ext i j
  exact GaussianInt.toComplex_star _

theorem scalarMap_sub : scalarMap (M-N) = scalarMap M - scalarMap N := by
  ext i j
  exact map_sub GaussianInt.toComplex _ _

theorem scalarMap_one : scalarMap (1 : IntBlock d) = 1 :=
  GaussianInt.toComplex.mapMatrix.map_one

theorem scalarMap_smul (c : GaussianInt) : scalarMap (c • M) = (c:ℂ) • scalarMap M := by
  ext i j
  exact map_mul GaussianInt.toComplex _ _

theorem scalarMap_injective : Function.Injective (scalarMap (d := d)) := by
  intro M N h
  exact Matrix.ext fun i j =>
    GaussianInt.toComplex_injective (congrFun (congrFun h i) j)

theorem scalarMap_trace : (M.trace : ℂ) = (scalarMap M).trace := by
  change GaussianInt.toComplex (∑ i, M i i) = _
  rw [map_sum]
  rfl

end BoundaryDomains.FiniteTest
