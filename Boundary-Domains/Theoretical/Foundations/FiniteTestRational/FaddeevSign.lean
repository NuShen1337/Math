import Theoretical.Foundations.FiniteTestRational.DiagonalStep
import Theoretical.Foundations.FiniteTestRational.SpectralSigns

/-! # The factorial-scaled characteristic coefficients test positive semidefiniteness -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem faddeev {M : Square d} (hm : M.IsHermitian) :
    (∀ k < d, 0 ≤ (traceTest M k).re) ↔ M.PosSemidef := by
  rw [hm.posSemidef_iff_eigenvalues_nonneg,← sign_criterion]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [trace_coeff hm]
  have h : 0 < ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  simp [mul_nonneg_iff_of_pos_left h]

end BoundaryDomains.FiniteTest
