import Paper.Bounds.WorstCase.MaxCost
import Paper.Bounds.WorstCase.GramWitness
import Paper.Bounds.WorstCase.MetricWitness
import Theoretical.Bounds.WorstCase.ShortTable

/-! # Volume III, Theorem 2.1, with explicit comparison constants and attainment -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

variable {γ : ℝ}

theorem metric_lower (hn : 2 ≤ n) (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) (hs : 4*p ≤ s) (hΔ : 44*p-1 ≤ Δ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ∃ m ∈ metricValues s Δ n Φ ε, scale n ε / (4*p+288*4000*20/γ) ≤ (m:ℝ) := by
  have hg : 0 < γ := by rw [hγ]; exact lt_min zero_lt_one (by nlinarith)
  have hp' : 1 ≤ p := by omega
  have hp'' : (1:ℝ) ≤ p := by exact_mod_cast hp'
  by_cases hc : 2*(2*p) ≤ n
  · obtain ⟨k,hk,hL,hu⟩ := cluster_size _ (by omega) hc
    obtain ⟨m,hm,hl⟩ := metric_witness_large hk hΦ hγ hp hL hs hΔ he he'
    have hu' : Real.sqrt n ≤ (4*p:ℝ)*k := by push_cast at hu; linarith
    have h := scale_obstruction (a := 288*4000*20/γ) (by positivity) (by positivity) hk hu' he
    rw [div_mul_eq_mul_div] at h
    exact ⟨m,hm,h.trans hl⟩
  · obtain ⟨m,hm,hl⟩ := two_points (s := s) (Δ := Δ) hn (by omega) (by omega) hΦ he
    refine ⟨m,hm,le_trans ?_ hl⟩
    rw [div_le_one (by positivity)]
    refine (scale_le n he).2.1.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    have h : n ≤ (4*p)^2 := le_trans (by omega : n ≤ 4*p) (Nat.le_self_pow (by decide) _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h⟩

theorem real_gram (hn : 2 ≤ n) (hs : 2 ≤ s) (hΔ : 21 ≤ Δ)
    (hR : 1 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    worstGram ℝ s Δ n R ε ∈ gramValues ℝ s Δ n R ε ∧
    (R:ℝ) * scale n ε / (2+24*4000*20) ≤ (worstGram ℝ s Δ n R ε:ℝ) ∧
    (worstGram ℝ s Δ n R ε:ℝ) ≤ gramConstant s Δ * R * scale n ε := by
  exact maximum_sandwich (fun _ => real_values hR he he') (gram_lower ℝ hn hs hΔ hR he)

theorem complex_gram (hn : 2 ≤ n) (hs : 2 ≤ s) (hΔ : 21 ≤ Δ)
    (hR : 1 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    worstGram ℂ s Δ n R ε ∈ gramValues ℂ s Δ n R ε ∧
    (R:ℝ) * scale n ε / (2+24*4000*20) ≤ (worstGram ℂ s Δ n R ε:ℝ) ∧
    (worstGram ℂ s Δ n R ε:ℝ) ≤ gramConstant s Δ * R * scale n ε := by
  exact maximum_sandwich (fun _ => complex_values hR he he') (gram_lower ℂ hn hs hΔ hR he)

theorem metric (hn : 2 ≤ n) (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) (hs : 4*p ≤ s) (hΔ : 44*p-1 ≤ Δ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    worstMetric s Δ n Φ ε ∈ metricValues s Δ n Φ ε ∧
    scale n ε / (4*p+288*4000*20/γ) ≤ (worstMetric s Δ n Φ ε:ℝ) ∧
    (worstMetric s Δ n Φ ε:ℝ) ≤ metricConstant s Δ Φ * scale n ε := by
  exact maximum_sandwich (fun _ => metric_values (zero_lt_one.trans hΦ) he he')
    (metric_lower hn hΦ hγ hp hs hΔ he he')

end BoundaryDomains.Bounds.Worst
