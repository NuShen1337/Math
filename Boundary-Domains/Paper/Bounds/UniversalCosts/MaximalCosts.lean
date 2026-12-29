import Theoretical.Bounds.UniversalCosts.EmptyDegrees
import Theoretical.Bounds.UniversalCosts.RawCost

/-! # Maximum of the least dimensions for every nonempty input class -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem gram_maximum (K : Type) [RCLike K] (s Δ n R : ℕ) (he : 0 ≤ ε) :
    IsGreatest (gramValues K s Δ n R ε) (worstGram K s Δ n R ε) ↔
      n = 0 ∨ 1 ≤ s ∧ 1 ≤ R := by
  rw [← gram_nonempty K s Δ n R ε]
  have hb : BddAbove (gramValues K s Δ n R ε) :=
    ⟨n*R,fun _ h => gram_value_bound he h⟩
  exact ⟨fun h => ⟨_,h.1⟩,fun hn => ⟨Nat.sSup_mem hn hb,fun _ h => le_csSup hb h⟩⟩

theorem metric_maximum (s Δ n : ℕ) (he : 0 ≤ ε) (hp : 1 < Φ) :
    IsGreatest (metricValues s Δ n Φ ε) (worstMetric s Δ n Φ ε) ↔
      n = 0 ∨ 1 ≤ s := by
  rw [← metric_nonempty s Δ n ε hp]
  have hb : BddAbove (metricValues s Δ n Φ ε) :=
    ⟨n-1,fun _ h => metric_value_bound he h⟩
  exact ⟨fun h => ⟨_,h.1⟩,fun hn => ⟨Nat.sSup_mem hn hb,fun _ h => le_csSup hb h⟩⟩

theorem universal_costs (K : Type) [RCLike K] (Δ n : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ R)
    (he : 0 ≤ ε) (hp : 1 < Φ) :
    IsGreatest (gramValues K s Δ n R ε) (worstGram K s Δ n R ε) ∧
    worstGram K s Δ n R ε ≤ n*R ∧
    IsGreatest (metricValues s Δ n Φ ε) (worstMetric s Δ n Φ ε) ∧
    worstMetric s Δ n Φ ε ≤ n-1 := by
  have hg := (gram_maximum K s Δ n R he).mpr (Or.inr ⟨hs,hr⟩)
  have hm := (metric_maximum s Δ n he hp).mpr (Or.inr hs)
  exact ⟨hg,gram_value_bound he hg.1,hm,metric_value_bound he hm.1⟩

end BoundaryDomains.Bounds.Worst
