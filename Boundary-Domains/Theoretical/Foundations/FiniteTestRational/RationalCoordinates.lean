import Theoretical.Foundations.FiniteTestRational.ScaleHermitian

/-! # Recognizing real rational entries among Gaussian fractions -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem gaussian_coordinate (b : ℕ) (U : IntBlock d) (i j : Fin d) :
    Coeff.gaussian.admits (unpack b U i j) := by
  refine ⟨((U i j).re : ℚ) / b,((U i j).im : ℚ) / b,?_⟩
  simp only [unpack,Matrix.smul_apply,smul_eq_mul,scalarMap,Matrix.map_apply,
    GaussianInt.toComplex_def]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem rational_coordinate {b : ℕ} (U : IntBlock d) (hb : 0 < b) (i j : Fin d) :
    (U i j).im = 0 ↔ Coeff.rational.admits (unpack b U i j) := by
  constructor
  · intro h
    refine ⟨((U i j).re : ℚ) / b,?_⟩
    simp [unpack,scalarMap,GaussianInt.toComplex_def,h,div_eq_mul_inv,mul_comm]
  · rintro ⟨q,hq⟩
    have hu : ((U i j).im : ℝ) = 0 := by
      rw [GaussianInt.intCast_im]
      change (scalarMap U i j).im = _
      rw [scalar_unpack U hb,Matrix.smul_apply,smul_eq_mul,hq]
      simp
    exact_mod_cast hu

end BoundaryDomains.FiniteTest
