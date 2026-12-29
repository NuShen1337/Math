import Theoretical.Inverse.TraceMetric.StarBall

/-! # A scalar multiple of a contraction and separate continuity of products -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.rescale (F : FiniteFactor τ) (X : R) :
    ∃ c : ℂ, c ≠ 0 ∧ InBall τ (c • X) := by
  obtain ⟨C,hC⟩ := F.boundedLeft X
  obtain ⟨a,ha⟩ := exists_gt (max C 1)
  have hp : 1 < a := lt_of_le_of_lt (le_max_right _ _) ha
  have hp' : 0 < a := by linarith
  have hu : C ≤ a^2 := by nlinarith [lt_of_le_of_lt (le_max_left _ _) ha]
  refine ⟨(a:ℂ)⁻¹,by positivity,fun Y => ?_⟩
  rw [smul_mul_assoc,F.qscale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
    inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact (hC Y).trans (mul_le_mul_of_nonneg_right hu (F.nonneg _))

theorem FiniteFactor.mul_cont (F : FiniteFactor τ) (X : R) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A, lengthTwo τ A < δ →
      lengthTwo τ (X*A) < ε ∧ lengthTwo τ (A*X) < ε := by
  obtain ⟨c,hc,hu⟩ := F.rescale X
  have hc' := norm_pos_iff.mpr hc
  refine ⟨‖c‖*ε,by positivity,fun A h => ?_⟩
  have h₁ := (F.left_ball hu A).trans_lt h
  have h₂ := (F.right_ball hu A).trans_lt h
  rw [smul_mul_assoc,F.length_scale] at h₁
  rw [mul_smul_comm,F.length_scale] at h₂
  exact ⟨lt_of_mul_lt_mul_left h₁ hc'.le,lt_of_mul_lt_mul_left h₂ hc'.le⟩

end BoundaryDomains.Tracial
