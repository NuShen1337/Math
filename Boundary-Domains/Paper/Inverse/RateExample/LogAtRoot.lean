import Theoretical.Inverse.RateExample.RootAsymptotic
import Paper.Inverse.Assembly.Tolerance

/-! # The first full logarithmic order stays minimal under square-root slack -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {F : Coeff} {z a b c C : ℝ} {m d D Q : ℕ}

theorem log_at_root (h : Law G Q (fun z => log (1/z))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d m,
      Minimum F G.Adj z Q d ∧ Minimum F G.Adj z (Q-√z) d ∧
      Minimum F G.Adj 0 (Q-√z) m ∧ a*log (1/z) ≤ d ∧ (d:ℝ) ≤ b*log (1/z) ∧
      (d:ℝ) < 1/√z ∧ 1/√z ≤ (m:ℝ) ∧ d < m := by
  obtain ⟨a,b,_,ha,hb,_,hzero,hw⟩ := h.bounds
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [root_small,root_log_preference b,hw] with z hz hsize hw' F
  obtain ⟨d,hd,hl,hu,_⟩ := hw' F
  obtain ⟨m,hm,hm',_⟩ := hzero F _ hz.2.1 hz.2.2
  have ht := hu.trans_lt hsize
  have he := no_saving hd hz.2.1 ((lt_div_iff₀ hz.2.1).mp ht).le
  exact ⟨d,m,hd,he,hm,hl,hu,ht,hm',by exact_mod_cast ht.trans_le hm'⟩

end BoundaryDomains.Rates
