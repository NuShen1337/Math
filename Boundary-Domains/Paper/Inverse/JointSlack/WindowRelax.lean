import Paper.Inverse.Assembly.Transfer
import Paper.Inverse.Assembly.Tolerance

/-! # A strict complex near-optimizer supplies all four positive-window fields -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem minimum_at_positive (hz : 0 < z)
    (h : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ d, Minimum F E w a d) :
    ∃ d, Minimum F E z a d := by
  obtain ⟨w,⟨d,hd⟩,hw⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hz))).exists
  obtain ⟨m,_,hm⟩ := (hd.hit.relax (le_of_lt hw) le_rfl).exists_minimum
  exact ⟨m,hm⟩

theorem slack_shift (h : strict .complex G.Adj = Q-v)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ d : ℕ, Minimum .complex G.Adj 0 (strict .complex G.Adj-t) d ∧ (d:ℝ) ≤ C/t)
    (hz : 0 < z) (hl : v < ε) (hu : ε-v ≤ 1) (F : Coeff) :
    ∃ m, Reaches F G.Adj z (Q-ε) m ∧ (m:ℝ) ≤ 2*C/(ε-v) := by
  obtain ⟨d,hd,hb⟩ := hs (ε-v) (sub_pos.mpr hl) hu
  have hm := (hd.hit.realify.rational_of_real hz).of_rational F
  rw [h,show (Q:ℝ)-v-(ε-v)=Q-ε by ring] at hm
  refine ⟨d+d,hm,?_⟩
  rw [Nat.cast_add,← two_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem slack_joint (h : strict .complex G.Adj = Q)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ d : ℕ, Minimum .complex G.Adj 0 (strict .complex G.Adj-t) d ∧ (d:ℝ) ≤ C/t)
    (hz : 0 < z) (hd : Minimum F G.Adj z Q d) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ D, Minimum F G.Adj z (Q-ε) D ∧
      min (1/ε) (d:ℝ) ≤ (D:ℝ) ∧ (D:ℝ) ≤ min (2*C/ε) (d:ℝ) := by
  obtain ⟨m,hm,hb⟩ := slack_shift (v:=0) (Q:=Q) (by simpa using h)
    hs hz he (by simpa using hu) F
  rw [sub_zero] at hb
  exact two_tolerance hd he hm hb

end BoundaryDomains.Joint
