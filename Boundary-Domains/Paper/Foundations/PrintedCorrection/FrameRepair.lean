import Theoretical.Foundations.PrintedCorrection.FrameLoss
import Theoretical.Foundations.PrintedCorrection.FillerCost
import Theoretical.Inverse.Cells.SwapRanks

/-! # One rank comparison in the variable-width reader -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

open Gauge

variable {P : Table (Site k) d}

theorem close_edge (hz : 0 ≤ z) (k c : ℕ) {U : Square d} (h : ‖U‖ ≤ z) :
    Near (scale k hz c) 1 U 0 := by
  refine ⟨0,?_,?_⟩
  · rw [sub_zero,sub_zero,Nat.cast_one,one_mul]
    exact h.trans (scale_large k hz c).1
  · rw [rank_zero,Nat.cast_zero]
    exact mul_nonneg (by positivity) (scale k hz c).valid

theorem related_rows (h : Fits F tests z P) (hz : 0 ≤ z)
    (hw : ((k:ℝ)+4)*z < 1) (j : Arm k) :
    ∃ W : Compiler.Panels d, Compiler.Related (scale k hz (loss P)) W ∧
      ∀ i, (Compiler.firstAxis W i).rank = (P (row j .r₁ (.inl (i,false)))).rank := by
  choose W hw' hf hr he hs using fun p =>
    resolved_panel hz hw (row_fits h j p) (panel_loss P j p)
  refine ⟨W,⟨?_,?_,?_⟩,fun i => hr .r₁ (i,false)⟩
  · intro p
    exact active_full _ (hw' p) (hf p)
  · intro p q i
    exact (hs p i).trans (hs q i).rev
  · intro c hc r t w
    have hm := (he c.row (position c.left r t)).mul (he c.column (position c.right (!r) w))
      ((hw' c.column).proj _).norm_le_one (h.proj _).norm_le_one
    exact hm.trans (close_edge hz k _ (cross_fits h j c hc r t w))

theorem arm_bound (h : Fits F tests z P) (hz : 0 ≤ z) (hw : ((k:ℝ)+4)*z < 1)
    (ht : 25670*(2*((k:ℝ)+4)^2*z) < 1) (i : Main k) :
    ((P (.inl i)).rank:ℝ) ≤ (P (.inl 0)).rank + 1284 * loss P := by
  refine Fin.cases (by simp) (fun j => ?_) i
  obtain ⟨W,hr,he⟩ := related_rows h hz hw j
  have hm : Permits (scale k hz (loss P)) 25670 := fun _ => by norm_num [scale]; exact ht
  have hh := hr.one_rank hm false
  rw [Bool.not_false,he true,he false,row_frame,row_frame,slot,slot] at hh
  norm_num [scale,Allowance.charge] at hh
  linarith [Nat.cast_nonneg (α := ℝ) (loss P)]

end BoundaryDomains.PrintedCorrection
