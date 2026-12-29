import Paper.Inverse.JointSlack.PowerCost

/-! # All positive windows and every score slack through one -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem zero_gap_slack (h : strict .complex G.Adj = Q)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ d : ℕ, Minimum .complex G.Adj 0 (strict .complex G.Adj-t) d ∧ (d:ℝ) ≤ C/t)
    (hc : 0 < c) (ha : 0 < α)
    (hw : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d, Minimum F G.Adj z Q d ∧ c*z^(-α) ≤ log d) :
    (∀ F : Coeff, ∀ z : ℝ, 0 < z → ∃ d, Minimum F G.Adj z Q d ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ D, Minimum F G.Adj z (Q-ε) D ∧
        min (1/ε) (d:ℝ) ≤ (D:ℝ) ∧ (D:ℝ) ≤ min (2*C/ε) (d:ℝ)) ∧
    ∀ β : ℝ, 0 < β → ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ D, Minimum F G.Adj z (Q-z^β) D ∧
      z^(-β) ≤ D ∧ (D:ℝ) ≤ 2*C*z^(-β) := by
  refine ⟨?_,fun _ hb => power_cost h hs hc ha hw hb⟩
  intro F z hz
  obtain ⟨d,hd⟩ := minimum_at_positive (E := G.Adj) (F := F) (a := Q) hz (by
    filter_upwards [hw] with w hw'
    obtain ⟨d,hd,_⟩ := hw' F
    exact ⟨d,hd⟩)
  exact ⟨d,hd,fun _ he hu => slack_joint h hs hz hd he hu⟩

end BoundaryDomains.Joint
