import Theoretical.Inverse.Profiles.FastStep
import Theoretical.Inverse.Advance.OrbitBasics

/-! # One-sided propagation of errors between clock readings -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem upper_prop (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (h : x ≤ y+t) : L.slow x ≤ L.slow y+t := by
  rcases le_total x y with hxy|hxy
  · exact (L.slow_mono hx hy hxy).trans (le_add_of_nonneg_right ht)
  linarith only [(L.slow_diff hy hx hxy).2,h]

theorem lower_prop (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (h : x-t ≤ y) : L.fast x-t ≤ L.fast y := by
  rcases le_total x y with hxy|hxy
  · exact (sub_le_self _ ht).trans (L.fast_mono hx hy hxy)
  linarith only [(L.fast_diff hy.1 hxy).2,h]

theorem fast_iterate (j : ℕ) : L.fast^[j] 1 ∈ Set.Icc (0:ℝ) 1 := by
  induction j with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact L.fast_interval ih

end BoundaryDomains.Clock.Curve
