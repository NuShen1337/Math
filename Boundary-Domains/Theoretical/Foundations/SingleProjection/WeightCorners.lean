import Theoretical.Foundations.Corners.CornerRead

/-! # Exact normalization of a corner, including order zero -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W : Type*} [Fintype V] [Fintype W] {d : ℕ} {w : ℝ}

theorem score_times_order (P : Table V d) :
    score P * d = (totalRank P : ℝ) := by
  by_cases hd : d = 0
  · subst d
    have h := totalRank_le P
    rw [mul_zero] at h
    simp [Nat.eq_zero_of_le_zero h]
  rw [score,div_mul_cancel₀ _ (by exact_mod_cast hd)]

theorem concrete_radius (n : ℕ) (hw : 0 < w) :
    let r := min (1/2) (w/4)
    let z := r^3 / ((n:ℝ)+1)
    0 < z ∧ 0 < r ∧ r < 1 ∧ (n:ℝ)*z ≤ r^3 ∧
      0 ≤ (z+r^2)/(1-r^2) ∧ (z+r^2)/(1-r^2) ≤ w := by
  intro r z
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have h₁ : r ≤ 1/2 := min_le_left _ _
  have h₂ : r ≤ w/4 := min_le_right _ _
  have hz : 0 < z := by unfold z; positivity
  have ht : ((n:ℝ)+1)*z = r^3 := by unfold z; field_simp
  have hd : 1/2 ≤ 1-r^2 := by nlinarith
  refine ⟨hz,hr,by linarith,by linarith,div_nonneg (by positivity) (by linarith),?_⟩
  apply (div_le_iff₀ (by linarith : 0 < 1-r^2)).mpr
  have h₃ : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r by linarith)]
  have h₄ : 2*r^2 ≤ r := by nlinarith
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hz.le,
    mul_le_mul_of_nonneg_left hd hw.le]

end BoundaryDomains.OrderAudit
