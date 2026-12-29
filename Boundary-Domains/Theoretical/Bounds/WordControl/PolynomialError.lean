import Theoretical.Bounds.WordControl.WordError
import Theoretical.Foundations.FiniteTestRational.BoundedNumerator

/-! # Polynomial observations in operator norm and normalized trace -/

noncomputable section
namespace BoundaryDomains.Bounds.Words

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V I J : Type} {d : ℕ} {P T : Table V d} {h z : ℝ}

theorem trace_norm (A : Square d) (hd : 0 < d) :
    ‖A.trace / (d:ℂ)‖ ≤ ‖A‖ := by
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < d)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => FiniteTest.coordinate_norm A i i).trans
  simp [mul_comm]

theorem polynomial_error [Fintype I] (hd : 0 < d) (hP : ∀ v, IsProjection (P v))
    (hT : ∀ v, IsProjection (T v)) (he : ∀ v, ‖P v-T v‖ ≤ h)
    (a : I → ℂ) (w : I → List (V × Bool)) :
    ‖evaluate P a w - evaluate T a w‖ ≤ h * weight a w ∧
    ‖(evaluate P a w).trace / (d:ℂ) - (evaluate T a w).trace / (d:ℂ)‖ ≤
      h * weight a w := by
  have hu : ‖evaluate P a w - evaluate T a w‖ ≤ h * weight a w := by
    rw [evaluate,evaluate,weight,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_sub,norm_smul]
    exact (mul_le_mul_of_nonneg_left (word_error hd hP hT he (w i)) (norm_nonneg _)).trans
      (le_of_eq (by ring))
  refine ⟨hu,?_⟩
  rw [← sub_div,← Matrix.trace_sub]
  exact (trace_norm _ hd).trans hu

end BoundaryDomains.Bounds.Words
