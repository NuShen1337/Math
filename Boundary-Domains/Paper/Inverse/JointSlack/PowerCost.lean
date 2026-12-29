import Paper.Inverse.JointSlack.WindowRelax
import Theoretical.Inverse.JointSlack.SmallSlacks

/-! # Power-law score errors put the order on the inverse score scale -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem power_cost (h : strict .complex G.Adj = Q)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ d : ℕ, Minimum .complex G.Adj 0 (strict .complex G.Adj-t) d ∧ (d:ℝ) ≤ C/t)
    (hc : 0 < c) (ha : 0 < α)
    (hw : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d, Minimum F G.Adj z Q d ∧ c*z^(-α) ≤ log d)
    (hb : 0 < β) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ D, Minimum F G.Adj z (Q-z^β) D ∧
      z^(-β) ≤ D ∧ (D:ℝ) ≤ 2*C*z^(-β) := by
  filter_upwards [hw,power_below_order hc ha β,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with z hz hpow hp h1 F
  have hp' : 0 < z := hp
  obtain ⟨d,hd,hlo⟩ := hz F
  have ht : 0 < z^β := by positivity
  obtain ⟨D,hD,hl,hu⟩ := slack_joint h hs hp' hd ht (rpow_le_one hp'.le (le_of_lt h1) hb.le)
  have hb' : 1/z^β = z^(-β) := by rw [one_div,rpow_neg hp'.le]
  rw [hb',min_eq_left (hpow d hd.hit.1 hlo)] at hl
  rw [rpow_neg hp'.le,← div_eq_mul_inv]
  rw [rpow_neg hp'.le] at hl
  exact ⟨D,hD,hl,hu.trans (min_le_left _ _)⟩

end BoundaryDomains.Joint
