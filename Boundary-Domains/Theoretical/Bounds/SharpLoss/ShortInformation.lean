import Theoretical.Bounds.SharpLoss.BinaryDistance
import Theoretical.Bounds.Binary.ChainCost
import Theoretical.Bounds.LinearSample.PosteriorDisagreement

/-! # The sharpened entropy comparison for all sign positions at once -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Real
open scoped Matrix Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] {w p : (A → Bool) → ℝ} {m k K Δ : ℕ}
variable {V E : Type} [Fintype E] {l r : E → V} {W : E → Weight A}

theorem sign_information (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) :
    (∑ a, moment w (fun x => (bias w a x-bias p a x)^2)) ≤ 4*excess w p := by
  have he : excess w p = ∑ a : A, (moment w (surprise w p (insert a (past a))) -
      moment w (surprise w p (past a))) := by
    rw [telescope (fun S => moment w (surprise w p S))]
    simp only [excess,surprise,full_size,empty_size,moment,mass,← Finset.sum_mul]
  rw [he,mul_sum]
  refine sum_le_sum fun a _ => ?_
  let f := fun y => surprise w p (insert a (past a)) y - surprise w p (past a) y
  have hf : moment w (surprise w p (insert a (past a)))-moment w (surprise w p (past a)) =
      moment w (average w (past a) f) := by
    rw [tower hw]
    simp only [f,moment,mul_sub,sum_sub_distrib]
  rw [hf,moment,moment,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw _).le
  rw [average_side a x (fun i => log (share w a x i / share p a x i)) (fun y h =>
    next_surprise hw hp h),show share w a x false = 1-share w a x true by
      linarith [share_sum hw a x],show share p a x false = 1-share p a x true by
        linarith [share_sum hp a x]]
  exact binary_four (positive_share hw _ _ _) (positive_share hp _ _ _)
    (share_lt_one hw a x) (share_lt_one hp a x)

theorem sample_four (hm : 0 < m) {w p : Weight (Grid m k K)}
    (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) :
    m*moment w (fun x => energy (sample p x - sample w x)) ≤ 4*excess w p := by
  refine le_trans ?_ (sign_information hw hp)
  rw [← moment_scale,← moment_sum w univ (fun a x => (bias w a x-bias p a x)^2)]
  refine moment_le hw fun x => ?_
  rw [energy_entries,Finset.sum_comm,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_le_sum fun j _ => sample_cell hm w p x i j

end BoundaryDomains.Bounds.Local
