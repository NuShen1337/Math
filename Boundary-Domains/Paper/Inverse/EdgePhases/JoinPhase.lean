import Paper.Inverse.EdgePhases.GraphPhase
import Paper.Inverse.PhaseBudget.MainBudgets

/-! # Keeping the same dimension under the independent-set join -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d M : ℕ} {z : ℝ}

theorem calibrated_join (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hw : ∀ j, calibration (p j) = edgeWidth j)
    (hp : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register 2 718) n),
      (p j).value X = eval X (mainTests unitCopies 2 j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z)
    (hM : 0 < M) (h : available Order M d) (hz : 0 < z) (hu : z ≤ 1/2^28)
    (hm : 10*Real.pi / (Real.sqrt 30 * z) ≤ M ∨ Real.pi / (719 * Real.sqrt 8 * z) ≤ M) :
    let B := globalQuota p
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    optimum .complex G.Adj (11*d) z = B := by
  let K := (⊥ : SimpleGraph (Fin (globalQuota p-1)))
  have hr := complete_unit_join (quota_lower p) (unit_floor_upper p hp H he)
    (main_windows unitCopies 2 p hp H he .complex) .complex
  obtain ⟨ξ,hξ,-⟩ := small_scalar M hM
  have hd := (h ξ hξ).1
  apply le_antisymm
  · obtain ⟨P,hP,hv⟩ := optimum_attained .complex (graphJoin H K).Adj (11*d) hz.le
    exact (hr.2.1 z hz hu).2 ⟨_,by positivity,P,hP,hv⟩
  · obtain ⟨P,hP,hv⟩ := optimum_attained .complex H.Adj (11*d) hz.le
    apply le_trans _ (join_zero_right K hP hz.le).le_optimum
    rw [padded_left,hv,calibrated_optimum p hw hp H he hM h hz (hu.trans (by norm_num)) hm]

end BoundaryDomains.Phase
