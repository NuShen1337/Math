import Statement.Foundations.Experiments.JoinData

/-! # The accumulated window after successive corner restrictions -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem next_window (hz : 0 ≤ z) (hu : z < 1) :
    (z+z^2)/(1-z^2) = z/(1-z) := by
  have h₁ : 0 < 1-z := by linarith
  have h₂ : 0 < 1-z^2 := by nlinarith
  field_simp
  ring

theorem peel_step (hz : 0 ≤ z) (h : ((k:ℝ)+1)*z ≤ 1/2) :
    z < 1 ∧ 0 ≤ z/(1-z) ∧ (k:ℝ)*(z/(1-z)) ≤ 1/2 ∧
    (z/(1-z))/(1-k*(z/(1-z))) = z/(1-((k:ℝ)+1)*z) := by
  have hx : z < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hy : 0 < 1-z := by linarith
  have hr : (k:ℝ)*(z/(1-z)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hy]
    linarith
  refine ⟨hx,div_nonneg hz hy.le,hr,?_⟩
  have hs : 0 < 1-k*(z/(1-z)) := by linarith
  have hb : 0 < 1-((k:ℝ)+1)*z := by linarith
  rw [div_eq_div_iff hs.ne' hb.ne']
  field_simp
  ring

theorem peeled_error (hz : 0 ≤ z) (h : (k:ℝ)*z ≤ 1/2) :
    0 ≤ z/(1-k*z) ∧ z ≤ z/(1-k*z) ∧ z/(1-k*z) ≤ 2*z := by
  have ht : 0 < 1-k*z := by linarith
  refine ⟨div_nonneg hz ht.le, (le_div_iff₀ ht).mpr ?_, (div_le_iff₀ ht).mpr ?_⟩
  · nlinarith [mul_nonneg hz (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz)]
  · nlinarith

end BoundaryDomains.Saturation
