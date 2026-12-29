import Paper.Inverse.PrimeBounds.DyadicCutoff
import Theoretical.Inverse.PrimeBounds.BudgetMonotone
import Paper.Inverse.AllOrders.AllUnitOrders

/-! # A common dyadic budget and every order from its square onward -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

open Program RankCost
open scoped Matrix Matrix.Norms.L2Operator

theorem dyadic_tail :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ j : ℕ,
      let L : ℕ := 2^j
      let B := budget Order L
      (L:ℝ) ≤ 32*log (1/t) ∧ log (10*Real.pi/t) ≤ (L:ℝ)/2-log (6*(Order:ℝ))-2*log L ∧
      (∀ D : Finset ℕ, D.card ≤ 2 → 10*Real.pi/((↑(∏ m ∈ pool Order L \ D,m):ℝ)) ≤ t) ∧
      0 < B ∧ log ((B^2:ℕ):ℝ) ≤ (288*32^3*log Order)*rate t ∧
      ∀ d ≥ B^2, ∃ X : BoundaryDomains.Table (Register 2 718) d, Feasible .complex X ∧
        ∀ j, ‖eval X (unitProgram j)‖ ≤ t := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  filter_upwards [self_mem_nhdsWithin,dyadic_room Forms.characteristic_prime.pos,
    time_tends.eventually (eventually_gt_atTop 1),coprime_orders] with t ht hh hu hg
  obtain ⟨j,hc,hl,he,hd,hq⟩ := hh
  refine ⟨j,hl,he,hd,budget_positive _ _,square_log_bound Order hu hc hl hq,fun d hb => ?_⟩
  exact bounded_conductor (zero_order .complex unitProgram (le_of_lt ht))
    (fun _ h _ g => orders_add h g) hg ((Nat.pow_le_pow_left (budget_mono Order hc) 2).trans hb)

end BoundaryDomains.Phase
