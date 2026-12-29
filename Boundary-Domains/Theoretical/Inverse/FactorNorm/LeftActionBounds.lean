import Statement.Inverse.FactorNorm.LeftActionNorm
import Theoretical.Inverse.TraceMetric.BoundedMultiplier

/-! # Bounds for the operator norm on the trace space -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem FiniteFactor.leftNorm_le (F : FiniteFactor τ) (X : R) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y, lengthTwo τ (X*Y) ≤ c * lengthTwo τ Y) : leftNorm τ X ≤ c := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨Y,rfl⟩
  change lengthTwo τ (X*Y) / lengthTwo τ Y ≤ c
  by_cases hy : Y = 0
  · rw [(F.length_zero Y).mpr hy,div_zero]
    exact hc
  exact (div_le_iff₀ ((nonneg_length τ Y).lt_of_ne (Ne.symm (mt (F.length_zero Y).mp hy)))).mpr (h Y)

theorem FiniteFactor.leftNorm_ratios (F : FiniteFactor τ) (X Y : R) :
    lengthTwo τ (X*Y) / lengthTwo τ Y ≤ leftNorm τ X := by
  obtain ⟨c,hc,h⟩ := F.rescale X
  have hp := norm_pos_iff.mpr hc
  apply le_csSup _ (Set.mem_range_self (f := fun Z => lengthTwo τ (X*Z) / lengthTwo τ Z) Y)
  refine ⟨‖c‖⁻¹,?_⟩
  rintro _ ⟨Z,rfl⟩
  change lengthTwo τ (X*Z) / lengthTwo τ Z ≤ ‖c‖⁻¹
  by_cases hz : Z = 0
  · rw [(F.length_zero Z).mpr hz,div_zero]
    exact inv_nonneg.mpr hp.le
  have hl := F.left_ball h Z
  rw [smul_mul_assoc,F.length_scale] at hl
  rw [div_le_iff₀ ((nonneg_length τ Z).lt_of_ne (Ne.symm (mt (F.length_zero Z).mp hz))),
    le_inv_mul_iff₀ hp]
  exact hl

theorem FiniteFactor.length_one (F : FiniteFactor τ) : lengthTwo τ 1 = 1 := by
  have h := F.normalized 1
  rw [map_one] at h
  simp [lengthTwo,squareTwo,h]

theorem FiniteFactor.length_le_leftNorm (F : FiniteFactor τ) (X : R) :
    lengthTwo τ X ≤ leftNorm τ X := by
  simpa [F.length_one] using F.leftNorm_ratios X 1

theorem FiniteFactor.leftNorm_nonneg (F : FiniteFactor τ) (X : R) :
    0 ≤ leftNorm τ X :=
  (nonneg_length _ _).trans (F.length_le_leftNorm X)

theorem FiniteFactor.leftNorm_bound (F : FiniteFactor τ) (X Y : R) :
    lengthTwo τ (X*Y) ≤ leftNorm τ X * lengthTwo τ Y := by
  by_cases hy : Y = 0
  · simp [hy,(F.length_zero 0).mpr rfl]
  exact (div_le_iff₀ ((nonneg_length τ Y).lt_of_ne (Ne.symm (mt (F.length_zero Y).mp hy)))).mp
    (F.leftNorm_ratios X Y)

theorem FiniteFactor.leftNorm_ball (F : FiniteFactor τ) (X : R) :
    leftNorm τ X ≤ 1 ↔ InBall τ X := by
  rw [F.ball_iff]
  constructor
  · intro h Y
    simpa using (F.leftNorm_bound X Y).trans (mul_le_mul_of_nonneg_right h (nonneg_length τ Y))
  · intro h
    exact F.leftNorm_le X zero_le_one fun Y => by simpa using h Y

end BoundaryDomains.Tracial
