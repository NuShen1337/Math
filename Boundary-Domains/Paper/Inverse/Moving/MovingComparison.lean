import Theoretical.Inverse.MovingForms.MovingUpper
import Theoretical.Inverse.MovingForms.MovingLower

/-! # Noncommuting lower and upper comparisons, uniformly in the index -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem moving_comparison :
    MonotoneOn L.fast (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |L.fast x-L.fast y| ≤ |x-y|) ∧
    ∀ (d : ℕ) (R H : Square d), 0 ≤ R → R ≤ 1 → 0 ≤ H → H ≤ 1 →
      ∀ (hy : (reading L.p L.q R H).IsHermitian)
        (hf : (nextReading L.p L.q R H).IsHermitian) (i : Fin d),
        L.fast (values hy i) ≤ values hf i ∧ values hf i ≤ L.slow (values hy i) := by
  refine ⟨L.fast_mono,?_,fun _ _ _ hR hR' hH hH' hy hf i =>
    ⟨L.lower_moving hR hR' hH hH' hy hf i,L.upper_moving hR hR' hH hH' hy hf i⟩⟩
  intro x hx y hy
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (L.fast_diff hx.1 h).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (L.fast_diff hx.1 h).2
  · rw [abs_of_nonneg (L.fast_diff hy.1 h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (L.fast_diff hy.1 h).2

end BoundaryDomains.Clock.Curve
