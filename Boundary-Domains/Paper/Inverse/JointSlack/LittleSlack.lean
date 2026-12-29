import Paper.Inverse.JointSlack.WindowRelax
import Theoretical.Inverse.JointSlack.SmallSlacks

/-! # A vanishing score error can leave the full-score minimum unchanged -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem no_gain {e : ℝ → ℝ}
    (hw : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d, Minimum F G.Adj z Q d ∧ log d ≤ C*z^(-α))
    (he : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < e z)
    (ht : Tendsto (fun z => log (1/e z) / z^(-α)) (𝓝[>] 0) atTop) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d, Minimum F G.Adj z Q d ∧
      e z*d < 1 ∧ Minimum F G.Adj z (Q-e z) d ∧ cost F G.Adj z (Q-e z) = cost F G.Adj z Q := by
  filter_upwards [hw,he,tiny_below_inverse he ht C] with z hz hp hsmall F
  obtain ⟨d,hd,hu⟩ := hz F
  have hs := hsmall _ hd.hit.1 hu
  have hm := no_saving hd hp (by rw [mul_comm]; exact hs.le)
  exact ⟨d,hd,hs,hm,hm.eq_cost.trans hd.eq_cost.symm⟩

end BoundaryDomains.Joint
