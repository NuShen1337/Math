import Theoretical.Inverse.AlgebraicInput.RealRootSearch
import Theoretical.Inverse.AlgebraicInput.ListRecovery
import Paper.Inverse.Shared.SharedCost

/-! # An effective common price from a polynomial and an isolating interval -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Program Forms CodeGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {A : Data} {c : Test} {x : ℝ} {d : ℕ} {F : Coeff} {X : Table SharedVar d}

theorem printed_cost (hm : 0 < c.m) (ha : Isolates (interval c) (c.m*x-c.k))
    (hl : 2 ≤ c.m*x-c.k) (hr : c.m*x-c.k < 3) (F : Coeff) :
    best F (printTest c).expr 0 = x := by
  change best F (divide (withUnits (rows c) c.k) c.m) 0 = x
  rw [strict_division _ _ hm,with_units_best,row_infimum ha,
    shared_best _ (interval c) ha hl hr,sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]

theorem printed_rate (hm : 0 < c.m) (ha : Isolates (interval c) (c.m*x-c.k))
    (hl : 2 ≤ c.m*x-c.k) (hr : c.m*x-c.k < 3) :
    ∀ᶠ n : ℕ in atTop, ∀ F, price F (printTest c).expr (c.m*8*n) 0 ≤ x + 1/n := by
  filter_upwards [shared_rate (interval c) ha hl hr,eventually_gt_atTop 0] with n hn hp
  intro F
  have he := price_divided_build F (withUnits (rows c) c.k) (8*n) hm (le_refl (0:ℝ))
  rw [mul_zero,with_units_price _ _ _ (Nat.mul_pos (by decide) hp),row_price ha,
    ← Nat.mul_assoc] at he
  refine he.trans ((div_le_iff₀ (by positivity : (0:ℝ) < c.m)).mpr ?_)
  have hh : (1:ℝ) ≤ c.m := by exact_mod_cast hm
  nlinarith [hn F,mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/n)]

theorem price_spec (hx : Defines A x) (h : Terminates (bracket A)) :
    let L := program A h
    let k := orderFactor A h
    0 < k ∧ (∀ F, best F L.expr 0 = x) ∧
      ∀ᶠ n : ℕ in atTop, ∀ F, price F L.expr (k*n) 0 ≤ x + 1/n := by
  dsimp only [program,orderFactor]
  have hi := bracket_interior hx
  cases hc : search (bracket A) h with
  | none =>
    have hz := (search_zero hi h).mp hc
    subst x
    refine ⟨one_pos,fun F => ?_,Eventually.of_forall fun n F => ?_⟩
    · exact le_antisymm ((best_le _ _ _ one_pos).trans_eq (zero_price F 1 Unit))
        (best_nonneg _ _ _)
    · exact (zero_price F _ Unit).trans_le (by positivity)
  | some c =>
    obtain ⟨hm,ha,hl,hr⟩ := search_spec hi h hc
    exact ⟨Nat.mul_pos hm (by decide),printed_cost hm ha hl hr,printed_rate hm ha hl hr⟩

theorem effective_shared (hx : Defines A x) (h₀ : 0 ≤ x) :
    ∃ h : Terminates (bracket A),
    let L := program A h
    let k := orderFactor A h
    0 < k ∧ (∀ F, best F L.expr 0 = x) ∧
      ∀ᶠ n : ℕ in atTop, ∃ X : Table L.V (k*n), Feasible .rational X ∧
        (numerator L.expr 0 X : ℝ)/(↑(k*n)) ≤ x + 1/n := by
  let h := search_terminates hx h₀
  obtain ⟨hk,hv,hr⟩ := price_spec hx h
  refine ⟨h,hk,hv,?_⟩
  filter_upwards [hr] with n hn
  obtain ⟨Y,hY,he⟩ := price_attained .rational (program A h).expr (orderFactor A h*n) 0
  exact ⟨Y,hY,he.trans_le (hn .rational)⟩

end BoundaryDomains.Isolator
