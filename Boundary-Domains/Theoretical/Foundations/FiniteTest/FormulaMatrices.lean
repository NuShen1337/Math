import Theoretical.Foundations.FiniteTest.MatrixLaws
import Theoretical.Foundations.FiniteTest.GapFactor

/-! # Matrix equalities and the polynomial operator-norm test -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (x : Assignment) (d : ℕ) (A B : ArrayExpr)

theorem entries_zero :
    0 ≤ (entries d A B).evaluate x ∧
      ((entries d A B).evaluate x = 0 ↔ mat x d A = mat x d B) := by
  rw [← Matrix.ext_iff]
  apply total_zero
  intro i
  apply total_zero
  intro j
  rw [Complex.ext_iff]
  exact ⟨(plus_zero (gap_zero _ _ _).1 (gap_zero _ _ _).1).1,
    (plus_zero (gap_zero _ _ _).1 (gap_zero _ _ _).1).2.trans
      (and_congr (gap_zero _ _ _).2 (gap_zero _ _ _).2)⟩

theorem imag_zero :
    0 ≤ (imag d A).evaluate x ∧
      ((imag d A).evaluate x = 0 ↔ ∀ i j, (mat x d A i j).im = 0) := by
  apply total_zero
  intro i
  apply total_zero
  intro j
  rw [sq_value]
  exact ⟨sq_nonneg _,sq_eq_zero_iff⟩

theorem norm_zero_test (z : ℚ) :
    0 ≤ (normTest d z A B).evaluate x ∧
      ((normTest d z A B).evaluate x = 0 ↔
        (mat x d A)ᴴ * mat x d A + (mat x d B)ᴴ * mat x d B =
          algebraMap ℝ (Square d) ((z:ℝ)^2)) := by
  simpa only [normTest,plus_value,times_eval,adj_value,target_value] using
    entries_zero x d (plus (times d (adj A) A) (times d (adj B) B)) (target z)

end BoundaryDomains.FiniteTest
