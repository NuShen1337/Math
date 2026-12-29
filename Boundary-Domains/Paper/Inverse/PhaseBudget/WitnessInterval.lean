import Theoretical.Inverse.PhaseBudget.InverseWindow
import Theoretical.Inverse.PhaseBudget.FirstWitness
import Theoretical.Inverse.PhaseBudget.OrderEscape
import Paper.Foundations.Resources.Stability

/-! # One physical order serves the entire interval above the inverted window -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem witness_interval (hδ : 0 < δ)
    (hw : ∀ F z, 0 < z → z ≤ δ → IsGreatest (spectrum F E z) q)
    (hb : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, log (d:ℝ) ≤ C * rate z ∧ ∀ F, Reaches F E z q d)
    (hc : 0 < c) (hK : 3*c^3*C < 1) : FullInterval E q δ c := by
  filter_upwards [(budget_tends hc).eventually hb,(budget_tends hc).eventually
    (small_windows hδ),inverse_window hc hK,eventually_gt_atTop 0] with D h h₁ h₂ hD
  obtain ⟨d,hl,he⟩ := h
  have hd := (he .complex).1
  have hlt : d < D := Nat.cast_lt.mp ((log_lt_log_iff (by positivity)
    (by positivity)).mp (hl.trans_lt h₂))
  refine ⟨h₁.1,h₁.2,d,hd,hlt,fun F z hz hu => ?_⟩
  have hp := h₁.1.trans_le hz
  have ha := hw F z hp hu
  have hs := (reaches_iff hd hp.le).mp ((he F).relax hz le_rfl)
  refine ⟨(window_cap ha hp.le hd).antisymm hs,?_⟩
  exact (capped_le hD (fun _ hm _ => window_cap ha hp.le hm)).antisymm
    (hs.trans (optimum_le_capped _ _ hp.le hd hlt.le))

end BoundaryDomains.Phase
