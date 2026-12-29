import Theoretical.Bounds.Binary.EntropyStep
import Theoretical.Bounds.Binary.Centering
import Theoretical.Bounds.Binary.PastOrder

/-! # The finite chain rule and two quadratic information bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem chain_cost (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z) :
    (∑ a, moment w (fun x => (bias w a x-bias p a x)^2)) ≤ 16*excess w p := by
  refine (sum_le_sum (fun a _ => cost_step hw hp a)).trans ?_
  rw [← Finset.mul_sum,telescope (fun S => moment w (surprise w p S))]
  simp only [excess,surprise,full_size,empty_size,moment,mass,← Finset.sum_mul,le_refl]

theorem bias_cost (hw : ∀ z, 0 < w z) :
    (∑ a, moment w (fun x => (bias w a x)^2)) ≤ 16*excess w (fun _ => 1) := by
  simpa only [fair_bias,sub_zero] using chain_cost (p:=fun _ => 1) hw (fun _ => one_pos)

end BoundaryDomains.Bounds.Local
