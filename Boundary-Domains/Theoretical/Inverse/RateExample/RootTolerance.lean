import Statement.Inverse.RateLaw.ShapeCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The reciprocal square root is cheaper than the full power cost -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {F : Coeff} {z a b c C : ℝ} {m d D Q : ℕ}

theorem root_small : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ 0 < √z ∧ √z ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with z hz h1
  exact ⟨hz,sqrt_pos.mpr hz,sqrt_le_one.mpr (le_of_lt h1)⟩

theorem root_power_preference (ha : 0 < a) (C : ℝ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, C/√z < a*(1/z) ∧ 1/√z ≤ a*(1/z) := by
  have ht : Tendsto (fun z : ℝ => √z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hc := ht.const_mul C
  rw [mul_zero] at hc
  filter_upwards [root_small,ht.eventually (gt_mem_nhds ha),
    hc.eventually (gt_mem_nhds ha)] with z hz hs ht'
  have hb (x : ℝ) (h : x*√z < a) : x/√z < a*(1/z) := by
    have hp := hz.2.1
    rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ hp hz.1]
    have hm := mul_lt_mul_of_pos_right h hp
    rwa [mul_assoc x,mul_self_sqrt hz.1.le] at hm
  exact ⟨hb C ht',(hb 1 (by rw [one_mul];exact hs)).le⟩

end BoundaryDomains.Rates
