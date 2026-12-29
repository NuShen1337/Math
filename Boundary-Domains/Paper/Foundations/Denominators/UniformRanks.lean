import Paper.Foundations.Denominators.Simultaneous
import Theoretical.Foundations.Tables.RankClosure

/-! # Finite caps recover every exact real rank vector in one window -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

open Filter Topology

theorem rank_equivalence [Fintype V] (E : V → V → Prop) (D : ℕ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → d ≤ D → ∀ s : V → ℕ,
      (∃ T : Table V d, Fits .real E 0 T ∧ ∀ v, (T v).rank = s v) ↔
        ∃ Q : Table V d, Fits .rational E z Q ∧
          (∃ b ≤ budget (Fintype.card V) D z, Clears b Q) ∧ ∀ v, (Q v).rank = s v := by
  have ha : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d : Fin (D+1), ∀ T : Table V d.val, Fits .real E z T →
      ∃ Q : Table V d.val, Fits .real E 0 Q ∧ ∀ v, (Q v).rank = (T v).rank :=
    eventually_all.mpr fun d => stabilize_ranks E d.val
  filter_upwards [self_mem_nhdsWithin,ha,(gt_mem_nhds (zero_lt_one : (0:ℝ) < 1) :
    ∀ᶠ z : ℝ in 𝓝 0, z < 1).filter_mono nhdsWithin_le_nhds] with z hz h ht
  intro d hd hm s
  constructor
  · rintro ⟨T,hp,hr⟩
    obtain ⟨b,hb,Q,hq,hc,hs,_⟩ := simultaneous_grid hd hz ht.le hp
    rw [zero_add] at hq
    exact ⟨Q,hq,⟨b,hb.trans (budget_mono_order hd hz hm),hc⟩,fun v => (hs v).trans (hr v)⟩
  · rintro ⟨Q,hq,_,hr⟩
    obtain ⟨T,hT,hs⟩ := h ⟨d,Nat.lt_succ_of_le hm⟩ Q (include_rational hq)
    exact ⟨T,hT,fun v => (hs v).trans (hr v)⟩

end BoundaryDomains.GridCost
