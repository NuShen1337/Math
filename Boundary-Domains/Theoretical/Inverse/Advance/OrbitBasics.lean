import Statement.Inverse.Advance.AdvanceData
import Theoretical.Inverse.Profiles.SlowStep

/-! # The decreasing positive orbit and its step lengths -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem slow_pos (hx : x ∈ Set.Ioc (0:ℝ) 1) : 0 < L.slow x := by
  obtain ⟨hs,he⟩ := L.site_spec (Set.Ioc_subset_Icc_self hx)
  have ht := L.arc_grow le_rfl hs.1 hs.2
  rw [L.arc_zero,he,sub_zero,sub_zero] at ht
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right L.slope_pos (L.site_positive hx)).trans_le ht)

theorem level_zero : L.levelAt 0 = 1 :=
  rfl

theorem level_next (j : ℕ) : L.levelAt (j+1) = L.slow (L.levelAt j) :=
  Function.iterate_succ_apply' _ _ _

theorem level_mem (j : ℕ) : L.levelAt j ∈ Set.Ioc (0:ℝ) 1 := by
  induction j with
  | zero => exact ⟨zero_lt_one,le_rfl⟩
  | succ j ih =>
    rw [level_next]
    exact ⟨L.slow_pos ih,(L.slow_interval (Set.Ioc_subset_Icc_self ih)).2⟩

theorem level_closed (j : ℕ) : L.levelAt j ∈ Set.Icc (0:ℝ) 1 :=
  Set.Ioc_subset_Icc_self (L.level_mem j)

theorem order_mem (j : ℕ) : L.orderAt j ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨L.site_positive (L.level_mem j),(L.site_spec (L.level_closed j)).1.2⟩

theorem order_closed (j : ℕ) : L.orderAt j ∈ Set.Icc (0:ℝ) 1 :=
  Set.Ioc_subset_Icc_self (L.order_mem j)

theorem order_read (j : ℕ) : L.arc (L.orderAt j) = L.levelAt j :=
  (L.site_spec (L.level_closed j)).2

theorem step_pos (j : ℕ) : 0 < L.stepAt j :=
  mul_pos L.c_pos (L.order_mem j).1

theorem level_step (j : ℕ) : L.levelAt (j+1) = L.levelAt j - L.stepAt j :=
  L.level_next j

theorem level_decreasing : Antitone L.levelAt := by
  apply antitone_nat_of_succ_le
  intro n
  rw [L.level_step]
  exact sub_le_self _ (L.step_pos n).le

theorem order_decreasing : Antitone L.orderAt := by
  intro j k h
  exact L.site_mono (L.level_closed k) (L.level_closed j) (L.level_decreasing h)

theorem step_decreasing : Antitone L.stepAt := by
  intro j k h
  exact mul_le_mul_of_nonneg_left (L.order_decreasing h) L.c_pos.le

end BoundaryDomains.Clock.Curve
