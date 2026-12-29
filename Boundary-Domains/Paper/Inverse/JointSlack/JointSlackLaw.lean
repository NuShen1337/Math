import Paper.Inverse.JointSlack.JointOrders
import Paper.Inverse.JointSlack.ShiftedTarget
import Paper.Inverse.JointSlack.ReadExponent
import Paper.Inverse.JointSlack.ZeroGapSlack
import Paper.Inverse.JointSlack.StrictBarrier
import Paper.Inverse.JointSlack.LittleSlack

/-! # Slack, exclusion and the recovered exponent for the same connected cubic graph -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem joint_slack_law (siegel : Factor.SiegelFourSquares)
    (hu : 0 ≤ u) (hu' : IsAlgebraic ℚ u) (hv : 0 ≤ v) (hv' : IsAlgebraic ℚ v)
    {a : ℚ} (ha : 0 < a) (hb : a < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ) (K c C : ℝ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      strict .rational A.Adj = Q-u-v ∧ strict .complex A.Adj = Q-v ∧
      (∀ F, soft F A.Adj = Q) ∧ 0 < K ∧ 0 < c ∧ 0 < C ∧
      (∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, IsGreatest (spectrum F A.Adj z) (Q:ℝ) ∧
        ∃ d, Minimum F A.Adj z Q d ∧ c*z^(-(a:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(a:ℝ))) ∧
      (∀ F, Tendsto (fun z => log (log (exp 1 + Phase.leastOrder F A.Adj Q z)) / log (1/z))
        (𝓝[>] 0) (𝓝 (a:ℝ))) ∧
      (∀ ε : ℝ, ε ≤ u+v → cost .rational A.Adj 0 (Q-ε) = ⊤) ∧
      (∀ ε : ℝ, ε ≤ v → cost .complex A.Adj 0 (Q-ε) = ⊤) ∧
      (∀ F : Coeff, ∀ z : ℝ, 0 < z → ∀ ε : ℝ, v < ε → ε-v ≤ 1 →
        ∃ D, Minimum F A.Adj z (Q-ε) D ∧ (D:ℝ) ≤ K/(ε-v)) ∧
      (∀ e : ℝ → ℝ, (∀ᶠ z : ℝ in 𝓝[>] 0, 0 < e z) →
        Tendsto (fun z => log (1/e z) / z^(-(a:ℝ))) (𝓝[>] 0) atTop →
        ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d, Minimum F A.Adj z Q d ∧
          e z*d < 1 ∧ Minimum F A.Adj z (Q-e z) d ∧
          cost F A.Adj z (Q-e z) = cost F A.Adj z Q) ∧
      (v = 0 →
        (∀ F : Coeff, ∀ z : ℝ, 0 < z → ∃ d, Minimum F A.Adj z Q d ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ D, Minimum F A.Adj z (Q-ε) D ∧
            min (1/ε) (d:ℝ) ≤ (D:ℝ) ∧ (D:ℝ) ≤ min (K/ε) (d:ℝ)) ∧
        ∀ β : ℝ, 0 < β → ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ D,
          Minimum F A.Adj z (Q-z^β) D ∧ z^(-β) ≤ D ∧ (D:ℝ) ≤ K*z^(-β)) := by
  obtain ⟨Y,i,A,Q,K,c,C,hconn,hdeg,hg,hq,ht,hs,hm,hK,hc,hC,hk,hw⟩ :=
    joint_orders siegel hu hu' hv hv' ha hb r
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  refine ⟨Y,i,A,Q,2*K,c,C,hconn,hdeg,hg,hq,ht,hs,by positivity,hc,hC,?_,?_,
    ?_,fun _ he => strict_infinite ht (hm _) he,?_,?_,?_⟩
  · filter_upwards [hw] with z hz F
    obtain ⟨h,d,hd,hl,hh⟩ := hz F
    exact ⟨maximum_of_envelope h hd,d,hd,hl,hh⟩
  · exact fun F => read_exponent hc hC ha'.le (hw.mono fun _ hz => (hz F).2)
  · rw [sub_sub] at hq
    exact fun _ he => strict_infinite hq (hm _) he
  · intro F z hz ε hε hε'
    obtain ⟨m,hM,hbnd⟩ := slack_shift ht hk hz hε hε' F
    obtain ⟨D,hD,hh⟩ := hM.exists_minimum
    exact ⟨D,hh,(by exact_mod_cast hD : (D:ℝ) ≤ m).trans hbnd⟩
  · intro e he hlim
    apply no_gain (C:=C) _ he hlim
    filter_upwards [hw] with z hz F
    obtain ⟨_,d,hd,_,hh⟩ := hz F
    exact ⟨d,hd,hh⟩
  · intro hv₀
    rw [hv₀,sub_zero] at ht
    apply zero_gap_slack ht hk hc ha'
    filter_upwards [hw] with z hz F
    obtain ⟨_,d,hd,hl,_⟩ := hz F
    exact ⟨d,hd,hl⟩

end BoundaryDomains.Joint
