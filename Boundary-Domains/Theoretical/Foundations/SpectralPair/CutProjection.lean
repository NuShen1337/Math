import Theoretical.Foundations.HermitianForms.DiagonalMetric
import Statement.Foundations.Experiments.Model

/-! # Projection rank and inverse square root at the two-thirds threshold -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open RankCost

variable {d : ℕ}

theorem cutoff_projection [NeZero d] (U : Frame d) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let P := resolve U (fun i => if a i ∈ Set.Icc (0:ℝ) (2/3) then 1 else 0)
    IsProjection P ∧ (1-P).rank = (univ.filter fun i => 2/3 < a i).card ∧
    ‖resolve U (fun i => (Real.sqrt (1-a i))⁻¹) * P‖ ≤ Real.sqrt 3 ∧
    ∀ i, 2/3 < a i → 1/9 < (a i-1/3)^2 := by
  intro P
  have hP : P = resolve U (fun i => if a i ≤ 2/3 then 1 else 0) := by
    simp [P,Set.mem_Icc,ha]
  rw [hP]
  refine ⟨⟨resolve_star _ _,?_⟩,?_,?_,?_⟩
  · rw [resolve_mul]
    congr 1
    funext i
    split <;> simp
  · rw [← resolve_one U,resolve_sub,resolve_rank]
    congr 1
    ext i
    by_cases h : a i ≤ 2/3
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  · rw [resolve_mul]
    refine resolve_norm _ _ (Real.sqrt_nonneg _) fun i => ?_
    by_cases h : a i ≤ 2/3
    · rw [ite_eq_left h,mul_one,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hpos : 0 < 1 - a i := by linarith
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt ((inv_le_iff_one_le_mul₀ hpos).mpr (by linarith))
    · simp only [ite_eq_right h,mul_zero,abs_zero]
      exact Real.sqrt_nonneg _
  · intro i hi
    nlinarith [sq_nonneg (a i-2/3)]

end BoundaryDomains.Forms
