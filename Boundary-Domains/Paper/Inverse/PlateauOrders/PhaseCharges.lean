import Paper.Inverse.PlateauOrders.SlopeBudget
import Theoretical.Inverse.SharedScore.GlobalCount

/-! # Both quadratic charges on the two floor graphs and their join -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {i : Aggregation}
  {d n l : ℕ} {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

open RootTable Forms LocalRepair RankCost Program Short Compiler Phase

theorem phase_graph_slopes (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (p₁ : Test unitCopies 2 718 → Row (Register 2 718))
    (hp₁ : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p₁ j).value X = eval X (mainTests unitCopies 2 j)) (H₁ : SimpleGraph (GlobalGraph p₁))
    (he₁ : ∀ F d z, optimum F H₁.Adj d z = optimum F (globalEdge p₁) d z) :
    let Q := globalQuota p
    let B := globalQuota p₁
    let J := graphJoin H₁ (⊥ : SimpleGraph (Fin (B-1)))
    SlopeOrders H Q ∧ SlopeOrders H₁ B ∧ SlopeOrders J B := by
  have hq : (globalQuota p:ℝ) < Fintype.card (GlobalGraph p) := by
    rw [global_size]
    exact_mod_cast (show globalQuota p < 11 * globalQuota p by have := quota_lower p; omega)
  have hb : (globalQuota p₁:ℝ) < Fintype.card (GlobalGraph p₁) := by
    rw [global_size]
    exact_mod_cast (show globalQuota p₁ < 11 * globalQuota p₁ by have := quota_lower p₁; omega)
  have hj : (globalQuota p₁:ℝ) < Fintype.card (GlobalGraph p₁ ⊕ Fin (globalQuota p₁-1)) := by
    rw [Fintype.card_sum,Nat.cast_add]
    exact hb.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hw := main_windows unitCopies 2 p₁ hp₁ H₁ he₁ .complex
  have hs := complete_unit_join (quota_lower p₁) (unit_floor_upper p₁ hp₁ H₁ he₁) hw .complex
  exact ⟨first_orders_slope (by norm_num) hq (main_windows 1 1 p hp H he .complex)
    (first_phase_budget p hp H he).1,first_orders_slope (by norm_num) hb hw
    (unit_phase_budget p₁ hp₁ H₁ he₁).1,first_orders_slope (by norm_num) hj hs.2.1
    (join_phase_budget p₁ hp₁ H₁ he₁).1⟩

end BoundaryDomains.Plateau
