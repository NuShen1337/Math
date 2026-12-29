import Statement.Inverse.PhaseBudget.BudgetWindow

/-! # Elementary identities on the cubic logarithmic scale -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem budget_log_tends :
    Tendsto (fun D : ℕ => log (D:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem double_log :
    Tendsto (fun D : ℕ => log (log (D:ℝ))) atTop atTop :=
  tendsto_log_atTop.comp budget_log_tends

theorem radius_tends (hc : 0 < c) : Tendsto (logRadius c) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (budget_log_tends.atTop_mul_atTop₀ double_log)).const_mul_atTop hc

theorem budget_tends (hc : 0 < c) : Tendsto (budgetWindow c) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero.comp (radius_tends hc),
    Eventually.of_forall fun _ => exp_pos _⟩

theorem cubic_root (hz : 0 ≤ z) : (z ^ (1/3:ℝ)) ^ 3 = z := by
  rw [← Real.rpow_mul_natCast hz]
  norm_num

theorem radius_identity (c : ℝ) (D : ℕ) :
    log (1/budgetWindow c D) = logRadius c D := by
  rw [budgetWindow,one_div,log_inv,log_exp,neg_neg]

end BoundaryDomains.Phase
