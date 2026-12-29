import Paper.Inverse.EffectiveLayers.LayerBounds
import Paper.Inverse.CostSwitching.LayerLaw

/-! # The numbered output has independent gaps and the required least orders -/

namespace BoundaryDomains.CodeGraph

open Real Filter Topology Program Clock Joint
open scoped Classical

variable {D₁ D₂ D₃ : Diagram} {q₁ q₂ q₃ : ℕ} {L : Curve} {u v C ρ : ℝ}

theorem Diagram.layers_spec (h₁ : CostLayer L D₁.G q₁ u 0) (h₂ : CostLayer L D₂.G q₂ 0 v)
    (hn : Compiled (neutral L.p L.q) D₃.G q₃ C ρ) (r : ℕ) :
    (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Connected ∧
    (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.IsRegularOfDegree 3 ∧
    r ≤ (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.girth ∧
    strict .rational (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj =
      (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 - u - v ∧
    strict .complex (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj =
      (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 - v ∧
    (∀ F, soft F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj =
      (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2) ∧
    (∀ F : Coeff, ∀ d : ℕ, 0 < d →
      optimum F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj d 0 ≤
        strict F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj - 1/d) ∧
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      envelope F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj z =
        (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 ∧
      ∃ d, Minimum F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj z
        (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 d ∧
        c*z^(-exponent L.p L.q) ≤ log d ∧ log d ≤ K*z^(-exponent L.p L.q) := by
  obtain ⟨hc,hd,hg,h,hl,hs⟩ := layer_bounds h₁ h₂ hn r
  obtain ⟨a,b,hf⟩ := profile_law h.upper hl
  refine ⟨hc,hd,hg,h.rat,h.analytic,h.all_soft hf,hs,?_⟩
  obtain ⟨c,K,hc',hk,hbounds⟩ := log_orders hf
  refine ⟨c,K,hc',hk,?_⟩
  filter_upwards [hbounds,h.interval hf] with z hz ht F
  exact ⟨ht F,hz F⟩

end BoundaryDomains.CodeGraph
