import Theoretical.Inverse.JointSlack.LogSandwich

/-! # Polynomial and much smaller score errors have different effects -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {z c C α β : ℝ} {d : ℕ}

theorem power_below_order (hc : 0 < c) (ha : 0 < α) (β : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → c*z^(-α) ≤ log d → z^(-β) ≤ d := by
  have ht : Tendsto (fun z : ℝ => β * (log (1/z) / (1/z)^α)) (𝓝[>] 0) (𝓝 0) := by
    simp only [one_div]
    simpa using ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul β
  filter_upwards [ht.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with z he hz d hd hl
  have hz' : 0 < z := hz
  have hs : β * (log (1/z) / (1/z)^α) < c := he
  simp only [one_div,inv_rpow hz'.le] at hs
  rw [← rpow_neg hz'.le,← mul_div_assoc] at hs
  apply (log_le_log_iff (by positivity) (by positivity : 0 < (d:ℝ))).mp
  rw [inverse_log_power hz']
  simp only [one_div] at *
  exact ((div_lt_iff₀ (by positivity : 0 < z^(-α))).mp hs).le.trans hl

theorem tiny_below_inverse {e : ℝ → ℝ}
    (he : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < e z)
    (ht : Tendsto (fun z => log (1 / e z) / z^(-α)) (𝓝[>] 0) atTop) (C : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → log d ≤ C*z^(-α) → e z * d < 1 := by
  filter_upwards [ht.eventually (eventually_gt_atTop C),he,self_mem_nhdsWithin]
    with z hz hp hn d hd hl
  have hn' : 0 < z := hn
  have h := (lt_div_iff₀ (by positivity : 0 < z^(-α))).mp hz
  have hi := (log_lt_log_iff (by positivity : 0 < (d:ℝ)) (by positivity : 0 < 1/e z)).mp
    (hl.trans_lt h)
  rwa [mul_comm,← lt_div_iff₀ hp]

end BoundaryDomains.Joint
