import Paper.Inverse.EdgePhases.TestWidths
import Paper.Inverse.EdgePhases.SplitError
import Paper.Inverse.EdgePhases.GlobalCross
import Paper.Foundations.GroupGraphs.RationalOrders

/-! # Either scalar estimate suffices at the exact physical order -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d M a b : ℕ} {z : ℝ}

theorem calibrated_optimum (p : Test a b 718 → Row (Register b 718))
    (hw : ∀ j, calibration (p j) = edgeWidth j)
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register b 718) n),
      (p j).value X = eval X (mainTests a b j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (hM : 0 < M) (h : available Order M d) (hz : 0 < z) (hu : z ≤ 1/2^27)
    (hm : 10*Real.pi / (Real.sqrt 30 * z) ≤ M ∨ Real.pi / (719 * Real.sqrt 8 * z) ≤ M) :
    optimum .complex H.Adj (11*d) z = globalQuota p := by
  have ha : 0 < d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ ≤ Real.sqrt (edgeWidth j) * z := by
    rcases hm with hm | hm
    · exact exact_word_edge a b hM h hz hm
    · exact split_word_edge a b hM h hz hm
  obtain ⟨hd,X,hx,hc⟩ := ha
  have ht (j) : ‖(p j).value X‖ ≤ Real.sqrt (calibration (p j)) * z := by
    rw [hw j,hp j]
    exact hc j
  obtain ⟨P,hP,hs⟩ := calibrated_score p hx hd hz.le ht
  rw [he]
  exact le_antisymm (global_cap _ p (by positivity) hz.le (hu.trans (by norm_num)))
    (hs.ge.trans hP.le_optimum)

end BoundaryDomains.Phase
