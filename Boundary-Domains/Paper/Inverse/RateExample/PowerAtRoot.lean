import Theoretical.Inverse.RateExample.RootTolerance
import Paper.Inverse.Assembly.Tolerance

/-! # A strict table reaches the relaxed power target below the first full order -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {F : Coeff} {z a b c C : ℝ} {m d D Q : ℕ}

theorem power_at_root (h : Law G Q (fun z => 1/z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d m D,
      Minimum F G.Adj z Q d ∧ Minimum F G.Adj 0 (Q-√z) m ∧
      Minimum F G.Adj z (Q-√z) D ∧
      1/√z ≤ (D:ℝ) ∧ D ≤ m ∧ (m:ℝ) ≤ C/√z ∧ m < d ∧
      optimum F G.Adj m z < Q := by
  obtain ⟨a,b,C,ha,_,hc,hzero,hw⟩ := h.bounds
  refine ⟨C,hc,?_⟩
  filter_upwards [root_small,root_power_preference ha C,hw] with z hz hsize hw' F
  obtain ⟨d,hd,hl,_,hp⟩ := hw' F
  obtain ⟨D,hD,hlo,_⟩ := hp _ hz.2.1 hz.2.2
  obtain ⟨m,hm,_,hhi⟩ := hzero F _ hz.2.1 hz.2.2
  have hb : m < d := by exact_mod_cast (hhi.trans_lt hsize.1).trans_le hl
  rw [min_eq_left hsize.2] at hlo
  refine ⟨d,m,D,hd,hm,hD,hlo,hD.lower _ (hm.hit.relax hz.1.le le_rfl),hhi,hb,?_⟩
  exact lt_of_not_ge fun hx => hb.not_ge (hd.lower m ((reaches_iff hm.hit.1 hz.1.le).mpr hx))

end BoundaryDomains.Rates
