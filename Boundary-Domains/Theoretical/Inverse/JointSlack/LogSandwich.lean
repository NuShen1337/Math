import Theoretical.Inverse.JointSlack.NestedLogs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The positive-window exponent from the actual order function -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {z c C α β : ℝ} {d : ℕ}

theorem log_inverse_tends :
    Tendsto (fun z : ℝ => log (1/z)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem nested_limit (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ α)
    {D : ℝ → ℕ} (h : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < D z ∧
      c*z^(-α) ≤ log (D z) ∧ log (D z) ≤ C*z^(-α)) :
    Tendsto (fun z => log (log (exp 1 + D z)) / log (1/z)) (𝓝[>] 0) (𝓝 α) := by
  have ht (b : ℝ) : Tendsto (fun z : ℝ => b / log (1/z) + α) (𝓝[>] 0) (𝓝 α) := by
    simpa using (log_inverse_tends.const_div_atTop b).add_const α
  have he : ∀ᶠ z : ℝ in 𝓝[>] 0,
      log c / log (1/z) + α ≤ log (log (exp 1 + D z)) / log (1/z) ∧
      log (log (exp 1 + D z)) / log (1/z) ≤ log (C+log (exp 1+1)) / log (1/z) + α := by
    filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      log_inverse_tends.eventually (eventually_gt_atTop 0)] with z hz hp h1 hl
    obtain ⟨hd,hlo,hhi⟩ := hz
    obtain ⟨hx,hy⟩ := nested_bounds hc hC ha hp (le_of_lt h1) hd hlo hhi
    rw [le_div_iff₀ hl,div_le_iff₀ hl,add_mul,add_mul,div_mul_cancel₀ _ hl.ne',
      div_mul_cancel₀ _ hl.ne']
    exact ⟨hx,hy⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht _) (ht _)
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

end BoundaryDomains.Joint
