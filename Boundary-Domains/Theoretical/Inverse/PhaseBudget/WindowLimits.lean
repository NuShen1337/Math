import Theoretical.Inverse.PhaseBudget.WindowRatio

/-! # The inverse rate is asymptotic to three times the cube of the chosen constant -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem rate_quotient (hc : 0 < c) :
    Tendsto (fun D : ℕ => rate (budgetWindow c D) / log (D:ℝ)) atTop (𝓝 (3*c^3)) := by
  have ht : Tendsto (fun D : ℕ => log (log (log (D:ℝ))) / log (log (D:ℝ)))
      atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp double_log
  have h := (double_log.const_div_atTop (log c)).add
    ((ht.const_add 1).const_mul (1/3:ℝ))
  have hu := (tendsto_const_nhds (x := c^3)).div h (by norm_num)
  rw [show c^3 / (0+(1/3:ℝ)*(1+0)) = 3*c^3 by ring] at hu
  apply hu.congr'
  filter_upwards [budget_log_tends.eventually (eventually_gt_atTop 1)] with D hD
  exact (normalized_rate hc hD).symm

theorem rate_equivalent (hc : 0 < c) :
    (fun D : ℕ => rate (budgetWindow c D)) ~[atTop]
      (fun D => 3*c^3 * log (D:ℝ)) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := (rate_quotient hc).div_const (3*c^3)
    rw [div_self (by positivity)] at ht
    apply ht.congr'
    exact Eventually.of_forall fun D => by
      change rate _ / log (D:ℝ) / _ = _ / (3*c^3 * log (D:ℝ))
      rw [div_div,mul_comm (log _)]
  · filter_upwards [budget_log_tends.eventually (eventually_gt_atTop 0)] with D hD
    exact (mul_pos (by positivity) hD).ne'

end BoundaryDomains.Phase
