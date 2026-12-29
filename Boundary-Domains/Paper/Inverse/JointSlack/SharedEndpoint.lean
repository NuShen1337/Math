import Paper.Inverse.JointSlack.JointOrders
import Paper.Inverse.JointSlack.ShiftedTarget
import Paper.Inverse.JointSlack.ReadExponent

/-! # Two connected graphs with the same readings but different order exponents -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem endpoint_example (siegel : Factor.SiegelFourSquares) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (A : SimpleGraph V) (B : SimpleGraph W) (Q : ℕ) (c C : ℝ),
      A.Connected ∧ B.Connected ∧ 0 < c ∧ 0 < C ∧
      (∀ F : Coeff, strict F A.Adj = Q ∧ soft F A.Adj = Q ∧
        strict F B.Adj = Q ∧ soft F B.Adj = Q) ∧
      ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, IsGreatest (spectrum F A.Adj z) (Q:ℝ) ∧
        IsGreatest (spectrum F B.Adj z) (Q:ℝ) ∧
        ∃ d D, Minimum F A.Adj z Q d ∧ Minimum F B.Adj z Q D ∧
          c*z^(-(1/3:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(1/3:ℝ)) ∧
          c*z^(-(1/2:ℝ)) ≤ log D ∧ log D ≤ C*z^(-(1/2:ℝ)) := by
  have h₀ : IsAlgebraic ℚ (0:ℝ) := isAlgebraic_zero
  obtain ⟨V,i,A,q,_,c,C,h₁,_,_,hr,hc,hs,_,_,hc₁,hC₁,_,hw⟩ :=
    joint_orders siegel le_rfl h₀ le_rfl h₀ (a:=1/3) (by norm_num) (by norm_num) 0
  obtain ⟨W,j,B,p,_,b,H,h₂,_,_,hr',hc',hs',_,_,hc₂,hC₂,_,hw'⟩ :=
    joint_orders siegel le_rfl h₀ le_rfl h₀ (a:=1/2) (by norm_num) (by norm_num) 0
  simp only [sub_zero] at hr hc hr' hc'
  let Q := 1 + max q p
  have hq : 0 < Q-q := by unfold Q; omega
  have hp : 0 < Q-p := by unfold Q; omega
  have he : q + (Q-q) = Q := by omega
  have hf : p + (Q-p) = Q := by omega
  obtain ⟨x⟩ := h₁.nonempty
  obtain ⟨y⟩ := h₂.nonempty
  refine ⟨_,_,inferInstance,inferInstance,attachStar A x (Q-q),attachStar B y (Q-p),
    Q,min c b,max C H,connected_star h₁ _ _,connected_star h₂ _ _,
    lt_min hc₁ hc₂,hC₁.trans_le (le_max_left _ _),?_,?_⟩
  · intro F
    obtain ⟨ha,ha'⟩ := aligned_readings x hq he hr hc hs F
    exact ⟨ha,ha',aligned_readings y hp hf hr' hc' hs' F⟩
  filter_upwards [hw,hw',self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with z hz hz' hl hu F
  have hpos : 0 < z := hl
  obtain ⟨hA,d,hd,hd₁,hd₂⟩ := hz F
  obtain ⟨hB,D,hD,hD₁,hD₂⟩ := hz' F
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hd₁ hd₂ hD₁ hD₂
  obtain ⟨ha,hm⟩ := aligned_minimum x hq he hpos.le (le_of_lt hu) hA hd
  obtain ⟨hb,hn⟩ := aligned_minimum y hp hf hpos.le (le_of_lt hu) hB hD
  exact ⟨ha,hb,d,D,hm,hn,
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hd₁,
    hd₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hD₁,
    hD₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end BoundaryDomains.Joint
