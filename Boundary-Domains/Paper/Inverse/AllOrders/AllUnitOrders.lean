import Paper.Inverse.AllOrders.CoprimeSizes
import Theoretical.Inverse.AllOrders.ResidueBound

/-! # The unit program in every sufficiently large order -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

theorem all_unit_orders :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ R : ℕ,
      0 < R ∧ log (R:ℝ) ≤ C * rate t ∧ ∀ d ≥ R,
        ∃ X : BoundaryDomains.Table (Register 2 718) d, Feasible .complex X ∧
          ∀ j, ‖eval X (unitProgram j)‖ ≤ t := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  refine ⟨2*factor Order,mul_pos (by norm_num) (factor_pos _),?_⟩
  filter_upwards [self_mem_nhdsWithin,coprime_orders,budget_square_rate Order] with t ht hc hb
  refine ⟨_,pow_pos (budget_positive Order (cutoff t)) 2,hb,fun d hd => ?_⟩
  exact bounded_conductor (zero_order .complex unitProgram (le_of_lt ht))
    (fun _ h _ g => orders_add h g) hc hd

end BoundaryDomains.Phase
