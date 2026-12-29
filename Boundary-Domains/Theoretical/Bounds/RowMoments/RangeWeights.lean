import Theoretical.Bounds.Binary.RevealSum
import Theoretical.Bounds.Binary.ChainCost

/-! # Bounds for the predictable loss of variance -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem penalty_nonneg (c : A → ℝ) (w : Weight A) (x : Word A) : 0 ≤ penalty c w x := by
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem penalty_cap (hw : ∀ z, 0 < w z) (hn : normalized r c) (x : Word A) :
    penalty c w x ≤ m := by
  rw [← row_mass hn]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right (sq_nonneg _) (bias_square hw a x)

theorem penalty_cost (hw : ∀ z, 0 < w z) (hc : ∀ a, (c a)^2 ≤ t) (ht : 0 ≤ t) :
    moment w (penalty c w) ≤ t*(16*excess w (fun _ => 1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bias_cost hw) ht)
  unfold penalty
  rw [moment_sum w univ (fun a x => (c a)^2*(bias w a x)^2),Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [← moment_scale]
  exact moment_le hw fun x => mul_le_mul_of_nonneg_right (hc a) (sq_nonneg _)

theorem penalty_sq (hw : ∀ z, 0 < w z) (hn : normalized r c)
    (hc : ∀ a, (c a)^2 ≤ t) (ht : 0 ≤ t) :
    moment w (fun x => (penalty c w x)^2) ≤ m*(t*(16*excess w (fun _ => 1))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (penalty_cost hw hc ht) (Nat.cast_nonneg m))
  rw [← moment_scale]
  refine moment_le hw fun x => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (penalty_cap hw hn x) (penalty_nonneg c w x)

end BoundaryDomains.Bounds.Local
