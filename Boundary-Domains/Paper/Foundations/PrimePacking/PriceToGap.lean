import Paper.Foundations.PrimePacking.ProgramPacking
import Theoretical.Foundations.PrimePacking.LargeControl
import Paper.Foundations.GroupGraphs.JoinGraph

/-! # The join law applied to the compiled rows of a finite program -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

open Compiler Short

variable {J V : Type} [Fintype J] [Fintype V]

theorem unit_program_join (L : J → Expr V)
    (he : ∀ d, 0 < d → price .complex L d 0 = 1)
    (hw : ∀ t, 0 < t → ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table V d,
      Feasible .complex X ∧ ∀ i, ‖eval X (L i)‖ ≤ t)
    (R : Fin (rows L).length → Row (Wires L))
    (hr : ∀ i, ∀ {m} (Y : BoundaryDomains.Table (Wires L) m),
      (R i).value Y = eval Y (shorten L i)) :
    let H := undirected _ (global_irrefl R)
    let B := globalQuota R
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    3 ≤ B ∧ G.Connected ∧ Fintype.card (GlobalGraph R ⊕ Fin (B-1)) = 12*B-1 ∧
    ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
      (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
      strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) := by
  intro H B G
  obtain ⟨_,hs,hz⟩ := unit_program_packing L he hw R hr
  have hb := main_quota_ge_three R
  have hc := global_size R
  have : Nonempty (GlobalGraph R) := Fintype.card_pos_iff.mp
    (by rw [hc];exact Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hb))
  refine ⟨hb,connected_join H ?_,size_of_join hc hb,complete_unit_join hb hs hz⟩
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hb)

end BoundaryDomains.RootTable
