import Theoretical.Inverse.PhaseRates.PrimeScale

/-! # Halving the tolerance costs at most a factor of eight on the logarithmic scale -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem rate_at_least (hu : 1 < log (1/z)) : 1 ≤ rate z := by
  let x := log (1/z)
  have hx : 1 < x := hu
  have hn : log x ≤ x-1 := log_le_sub_one_of_pos (zero_lt_one.trans hx)
  change 1 ≤ x^3 / log x
  rw [le_div_iff₀ (log_pos hx),one_mul]
  have he : x ≤ x^3 := by
    simpa using (pow_le_pow_right₀ hx.le (by decide : 1 ≤ 3))
  exact hn.trans (by linarith)

theorem rate_half (hz : 0 < z) (hu : 1 < log (1/z)) :
    rate (z/2) ≤ 8 * rate z := by
  have h : log (1/(z/2)) = log (1/z) + log 2 := by
    rw [show 1/(z/2) = (1/z)*2 by ring,log_mul (by positivity) (by positivity)]
  let x := log (1/z)
  have hx : 1 < x := hu
  have h₁ : 0 < x := zero_lt_one.trans hx
  have h₂ := log_pos hx
  have h₃ : 0 < log 2 := log_pos (by norm_num)
  have h₄ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [rate,rate,h,← mul_div_assoc]
  change (x+log 2)^3 / log (x+log 2) ≤ 8*x^3 / log x
  apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ (x+log 2)^3) h₂
    (log_le_log h₁ (by linarith : x ≤ x+log 2))).trans
  apply div_le_div_of_nonneg_right _ h₂.le
  calc
    (x+log 2)^3 ≤ (2*x)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

theorem half_tends :
    Tendsto (fun z : ℝ => z/2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).div_const (2:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z/2
    exact div_pos hz (by norm_num)

end BoundaryDomains.Phase
