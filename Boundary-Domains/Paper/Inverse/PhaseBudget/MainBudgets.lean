import Paper.Inverse.PhaseBudget.StrictFloors
import Paper.Inverse.PhaseBudget.PhaseWindow
import Paper.Foundations.GroupGraphs.JoinGraph

/-! # First attainment on the two original graphs and their independent-set join -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

open RootTable Matrix Forms LocalRepair RankCost Program Short Compiler

theorem first_phase_budget (p : Test 1 1 718 → Row (Register 1 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 1 718) n),
      (p j).value X = eval X (mainTests 1 1 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z) :
    PhaseBudget H.Adj (globalQuota p) (1/2^27) := by
  obtain ⟨C,hC,hh⟩ := main_programme_rate 1 1
  have hs := strict_below_cap (by norm_num : (0:ℝ) < 1/2) (first_floor_upper p hp H he)
  exact phase_window hs (by norm_num) (main_windows 1 1 p hp H he)
    hC (physical_witness p hp H he hh)

theorem unit_phase_budget (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p j).value X = eval X (mainTests unitCopies 2 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z) :
    PhaseBudget H.Adj (globalQuota p) (1/2^27) := by
  obtain ⟨C,hC,hh⟩ := unit_rate
  have hs := strict_below_cap zero_lt_one (unit_floor_upper p hp H he)
  exact phase_window hs (by norm_num) (main_windows unitCopies 2 p hp H he)
    hC (physical_witness p hp H he hh)

theorem join_phase_budget (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p j).value X = eval X (mainTests unitCopies 2 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z) :
    let B := globalQuota p
    PhaseBudget (graphJoin H (⊥ : SimpleGraph (Fin (B-1)))).Adj B (1/2^28) := by
  let K : SimpleGraph (Fin (globalQuota p-1)) := ⊥
  have hr := complete_unit_join (quota_lower p) (unit_floor_upper p hp H he)
    (main_windows unitCopies 2 p hp H he .complex)
  have hs : strict .complex (graphJoin H K).Adj < globalQuota p :=
    (hr .complex).2.2.1.trans_lt (sub_lt_self _ zero_lt_one)
  obtain ⟨C,hC,hh⟩ := unit_rate
  exact phase_window hs (by norm_num) (fun F => (hr F).2.1)
    hC (join_witness K (physical_witness p hp H he hh))

end BoundaryDomains.Phase
