import Theoretical.Foundations.FiniteTestRational.DiagonalStep
import Mathlib.RingTheory.Polynomial.Vieta

/-! # Characteristic coefficients of the positive shift in the integer test -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Finset Polynomial Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d k : ℕ} {M : Square d}

theorem shifted_product (hm : M.IsHermitian) :
    (-M).charpoly = ∏ i, (X + C (hm.eigenvalues i : ℂ)) := by
  conv_lhs =>
    rw [hm.spectral_theorem,← map_neg,conjStarAlgAut_apply,charpoly_mul_comm,
      ← Matrix.mul_assoc]
  simp [charpoly_diagonal]

theorem trace_determinant (hm : M.IsHermitian) (hk : k < d) :
    (∀ t : ℂ, (-M).charpoly.eval t = (Matrix.scalar _ t + M).det) ∧
    (-M).charpoly.coeff (d-k-1) = traceTest M k / ((k+1).factorial : ℂ) := by
  constructor
  · intro t
    rw [Matrix.eval_charpoly,sub_neg_eq_add]
  have hs : d-k-1 ≤ (univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  rw [shifted_product hm,Finset.prod_X_add_C_coeff _ _ hs,card_univ,Fintype.card_fin,
    show d-(d-k-1) = k+1 by omega,trace_coeff hm,mul_div_cancel_left₀ _ (by positivity)]
  simp only [elementary,Complex.ofReal_sum,Complex.ofReal_prod]

end BoundaryDomains.FiniteTest
