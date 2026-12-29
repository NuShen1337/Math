import Theoretical.Bounds.Binary.ParentWeights
import Theoretical.Bounds.Binary.BinaryLog

/-! # Conditional divergence controls a squared change of bias -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem next_surprise (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) (h : y ∈ cell (past a) x) :
    surprise w p (insert a (past a)) y - surprise w p (past a) y =
      log (share w a x (y a) / share p a x (y a)) := by
  have he (r : Weight A) : share r a x (y a) =
      size r (insert a (past a)) y / size r (past a) y := by
    unfold share size
    rw [next_cell h,cell_eq (mem_cell.mp h)]
  rw [he,he]
  unfold surprise
  simp only [Real.log_div (positive_size hw _ _).ne' (positive_size hp _ _).ne',
      Real.log_div (div_pos (positive_size hw _ _) (positive_size hw _ _)).ne'
        (div_pos (positive_size hp _ _) (positive_size hp _ _)).ne',
      Real.log_div (positive_size hw _ _).ne' (positive_size hw _ _).ne',
      Real.log_div (positive_size hp _ _).ne' (positive_size hp _ _).ne']
  ring

theorem cost_step (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) (a : A) :
    moment w (fun x => (bias w a x-bias p a x)^2) ≤
      16*(moment w (surprise w p (insert a (past a)))-moment w (surprise w p (past a))) := by
  let f := fun y => surprise w p (insert a (past a)) y - surprise w p (past a) y
  have hf : moment w (surprise w p (insert a (past a)))-moment w (surprise w p (past a)) =
      moment w (average w (past a) f) := by
    rw [tower hw]
    simp only [f,moment,mul_sub,sum_sub_distrib]
  rw [hf,moment,moment,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw _).le
  rw [average_side a x (fun i => log (share w a x i / share p a x i)) (fun y h =>
    next_surprise hw hp h),show share w a x false = 1-share w a x true by
      linarith [share_sum hw a x],show share p a x false = 1-share p a x true by
        linarith [share_sum hp a x]]
  exact binary_log (positive_share hw _ _ _) (positive_share hp _ _ _)
    (share_lt_one hw a x) (share_lt_one hp a x)

end BoundaryDomains.Bounds.Local
