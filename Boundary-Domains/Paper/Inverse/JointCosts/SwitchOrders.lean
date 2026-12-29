import Theoretical.Inverse.JointCosts.TailGrowth
import Paper.Inverse.AllOrders.AllUnitOrders
import Paper.Inverse.Switches.LimitSwitch
import Theoretical.Inverse.Neutral.ClockLower
import Paper.Inverse.Switches.ArithmeticSwitch
import Paper.Inverse.Shared.SharedCost

/-! # The two switches work in every order allowed by the clock -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

variable {f : J → Expr W}

theorem limiting_orders (L : Curve) (f : J → Expr W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → 1*L.window d ≤ t →
      price .complex (limitGate f RootTable.unitProgram) d t = 0 := by
  obtain ⟨C,hC,hs⟩ := Phase.all_unit_orders
  filter_upwards [positive,phase_cost L hC,hs] with t ht he h d hd h₁
  obtain ⟨R,hr,hR,ha⟩ := h
  rw [one_mul,Curve.window] at h₁
  have hh := (height_test L ht hd).mp (le_trans (le_max_left _ _) h₁)
  have hl : log (R:ℝ) ≤ log d := by linarith
  have hrd : R ≤ d := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  obtain ⟨T,hT,hg⟩ := ha d hrd
  exact (no_charge _ ht.le hd).mpr (limited_on f ht.le hT hg)

theorem arithmetic_orders (L : Curve) (f : J → Expr W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → 1*L.window d ≤ t →
      price .complex (arithmetic f) d t = 0 := by
  filter_upwards [positive] with t ht d _ _
  exact le_antisymm ((price_antitone _ _ _ le_rfl ht.le).trans_eq (arithmetic_free f d))
    (price_nonneg _ _ _ _)

theorem switch_input (hu : 0 ≤ u) (ha : IsAlgebraic ℚ u) :
    ∃ (W J : Type) (_ : Fintype J) (f : J → Expr W) (k : ℕ), 0 < k ∧
      (∀ F, best F f 0 = u) ∧ ∀ᶠ n : ℕ in atTop,
        price .rational f (k*2^n) 0 ≤ u+loss n ∧ price .complex f (k*2^n) 0 ≤ u+loss n := by
  obtain ⟨Y,I,_,_,g,k,hk,hb,hg⟩ := shared_cost hu ha
  refine ⟨Y,I,_,g,k,hk,hb,?_⟩
  filter_upwards [dyadic.eventually hg] with n hn
  obtain ⟨T,hT,h⟩ := hn
  have hc : Feasible .complex T := fun v => ⟨(hT v).1,fun _ _ => trivial⟩
  rw [loss_eq]
  exact ⟨(price_le g _ hT).trans h,(price_le g _ hc).trans h⟩

end BoundaryDomains.Joint
