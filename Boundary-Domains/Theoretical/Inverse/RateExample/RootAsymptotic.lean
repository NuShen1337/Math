import Theoretical.Inverse.RateExample.RootTolerance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The full logarithmic cost is cheaper than the reciprocal square root -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {F : Coeff} {z a b c C : ℝ} {m d D Q : ℕ}

theorem root_log_preference (b : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, b*log (1/z) < 1/√z := by
  have ht : Tendsto (fun z : ℝ => b*(log (1/z) / (1/z)^(1/2:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simp only [one_div]
    simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul b
  filter_upwards [root_small,ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with z hz he
  have ht' : b*(log (1/z)/(1/z)^(1/2:ℝ)) < 1 := he
  have hp := hz.1
  rw [← mul_div_assoc,div_lt_one (by positivity),← sqrt_eq_rpow] at ht'
  simpa only [one_div,sqrt_inv] using ht'

end BoundaryDomains.Rates
