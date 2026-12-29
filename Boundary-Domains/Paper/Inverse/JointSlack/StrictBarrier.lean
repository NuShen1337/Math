import Statement.Inverse.Construction.Definitions
import Theoretical.Foundations.Tables.Optimality

/-! # The strict one-column loss excludes the endpoint of the forbidden interval -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem strict_barrier (h : strict F E = Q-v)
    (hl : ∀ d, 0 < d → optimum F E d 0 ≤ strict F E - 1/d)
    (he : ε ≤ v) : ∀ d, ¬Reaches F E 0 (Q-ε) d := by
  rintro d ⟨hd,P,hp,hs⟩
  have hk := (hs.trans hp.le_optimum).trans (hl d hd)
  have ht : 0 < 1/(d:ℝ) := by positivity
  linarith

theorem strict_infinite (h : strict F E = Q-v)
    (hl : ∀ d, 0 < d → optimum F E d 0 ≤ strict F E - 1/d)
    (he : ε ≤ v) : cost F E 0 (Q-ε) = ⊤ := by
  exact cost_eq_top_iff.mpr (strict_barrier h hl he)

end BoundaryDomains.Joint
