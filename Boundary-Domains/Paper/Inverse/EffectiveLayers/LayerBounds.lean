import Paper.Inverse.EffectiveCubic.CubicAlgorithm
import Theoretical.Inverse.EffectiveLayers.NumberedTransfer
import Paper.Inverse.CostSwitching.LayerConversion
import Paper.Inverse.JointCosts.JointAssembly

/-! # The three components set both values and the strict loss at each order -/

namespace BoundaryDomains.CodeGraph

open Real Filter Topology Program Clock Joint
open scoped Classical

variable {D₁ D₂ D₃ : Diagram} {q₁ q₂ q₃ : ℕ} {L : Curve} {u v C ρ : ℝ}

theorem Diagram.layer_bounds (h₁ : CostLayer L D₁.G q₁ u 0) (h₂ : CostLayer L D₂.G q₂ 0 v)
    (hn : Compiled (neutral L.p L.q) D₃.G q₃ C ρ) (r : ℕ) :
    (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Connected ∧
    (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.IsRegularOfDegree 3 ∧
    r ≤ (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.girth ∧
    CostLayer L (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 u v ∧
    LowerWindow L (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G (D₁.layers D₂ D₃ q₁ q₂ q₃ r).2 ∧
    ∀ F : Coeff, ∀ d : ℕ, 0 < d →
      optimum F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj d 0 ≤
        strict F (D₁.layers D₂ D₃ q₁ q₂ q₃ r).1.G.Adj - 1/d := by
  obtain ⟨hc,hd,hg,⟨b,s,hf⟩,_⟩ := (D₁.triple D₂ D₃).cubic_spec r
  have he := triple_transfer hf
  obtain ⟨h₃,hl,_⟩ := clock_component (L:=L) hn
  have h := h₁.add h₂
  have ht := h.add h₃.layer
  have hu := h.lower h₃.layer hl
  simp only [zero_add,add_zero] at ht
  refine ⟨hc,hd,hg,ht.shift he,lower_shift hu he,?_⟩
  intro F d hpos
  have hstrict : strict F D₃.G.Adj = q₃ := by
    linarith [hn.strictValue F,(neutral_endpoints F L.hq L.hp.le).1]
  exact strict_neutral_loss F he hstrict hpos (clock_no_full (L:=L) hn F d)

end BoundaryDomains.CodeGraph
