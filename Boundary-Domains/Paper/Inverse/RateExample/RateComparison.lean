import Paper.Inverse.RateExample.PowerAtRoot
import Paper.Inverse.RateExample.LogAtRoot
import Paper.Inverse.KnownAmount.PowerTapes

/-! # The two printed graphs at exponent one and square-root slack -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {F : Coeff} {z a b c C : ℝ} {m d D Q : ℕ}

open CodeGraph

theorem root_example (siegel : Factor.SiegelFourSquares) (g : ℕ) :
    let X := rateGraph false 1 g
    let Y := rateGraph true 1 g
    let A := X.1.G
    let B := Y.1.G
    let P := X.2
    let Q := Y.2
    A.Connected ∧ A.IsRegularOfDegree 3 ∧ g ≤ A.girth ∧
    B.Connected ∧ B.IsRegularOfDegree 3 ∧ g ≤ B.girth ∧
    (∀ F, strict F A.Adj = P ∧ soft F A.Adj = P ∧ strict F B.Adj = Q ∧ soft F B.Adj = Q) ∧
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F, ∃ d m D k n,
      Minimum F A.Adj z P d ∧ Minimum F A.Adj 0 (P-√z) m ∧
      Minimum F A.Adj z (P-√z) D ∧
      1/√z ≤ (D:ℝ) ∧ D ≤ m ∧ (m:ℝ) ≤ C/√z ∧ m < d ∧
      optimum F A.Adj m z < P ∧
      Minimum F B.Adj z Q k ∧ Minimum F B.Adj z (Q-√z) k ∧
      Minimum F B.Adj 0 (Q-√z) n ∧ a*log (1/z) ≤ k ∧ (k:ℝ) ≤ b*log (1/z) ∧
      (k:ℝ) < 1/√z ∧ 1/√z ≤ (n:ℝ) ∧ k < n := by
  obtain ⟨⟨hc,hd,hg,hX⟩,hc',hd',hg',hY⟩ := rate_outputs siegel (s:=1) (by norm_num) g
  simp only [Rat.cast_one,rpow_one] at hX hY
  obtain ⟨C,hC,hA⟩ := power_at_root hX
  obtain ⟨a,b,ha,hb,hB⟩ := log_at_root hY
  refine ⟨hc,hd,hg,hc',hd',hg',fun F =>
    ⟨(hX.endpoints F).1,(hX.endpoints F).2,hY.endpoints F⟩,a,b,C,ha,hb,hC,?_⟩
  filter_upwards [hA,hB] with z hz hz' F
  obtain ⟨d,m,D,ht,hu,hv,h₁,h₂,h₃,h₄,h₅⟩ := hz F
  obtain ⟨k,n,hk⟩ := hz' F
  exact ⟨d,m,D,k,n,ht,hu,hv,h₁,h₂,h₃,h₄,h₅,hk⟩

end BoundaryDomains.Rates
