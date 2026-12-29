import Theoretical.Inverse.MatrixSlots.SafeRanks
import Paper.Inverse.TraceAlgebra.DiffuseTrace

/-! # The integer reserve tends to the requested real trace -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem slot_limit (hx : 0 ≤ x) (hu : x ≤ 1) :
    Tendsto (fun n : ℕ => (slotHeight x n : ℝ)/n) atTop (𝓝 x) := by
  have h := (Tracial.approaching_rank (1-x) (by linarith)).const_sub (1:ℝ)
  rw [sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [slotHeight,Nat.cast_sub (slot_floor n hx hu),sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem reserved_limit {r : ℕ → ℕ} {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    (hr : Tendsto (fun n : ℕ => (r n:ℝ)/n) (w : Filter ℕ) (𝓝 y))
    (hx : 0 ≤ x) (hu : x ≤ 1) (he : x ≤ y) :
    Tendsto (fun n : ℕ => (max (r n) (slotHeight x n):ℝ)/n) (w : Filter ℕ) (𝓝 y) := by
  have ht := hr.max ((slot_limit hx hu).mono_left hw)
  rw [max_eq_left he] at ht
  apply ht.congr
  intro n
  exact max_div_div_right (Nat.cast_nonneg n : (0:ℝ) ≤ n) _ _

end BoundaryDomains.RankRing
