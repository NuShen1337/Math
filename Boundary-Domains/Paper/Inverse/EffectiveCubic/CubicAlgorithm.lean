import Statement.Inverse.EffectiveCubic.CubicDiagram
import Theoretical.Inverse.EffectiveCubic.NumberedPaths
import Paper.Inverse.EffectiveCubic.NumberedPorts

/-! # The output diagram realizes cubic conversion with the computed integer shift -/

namespace BoundaryDomains.CodeGraph

open Cubic SimpleGraph
open scoped Classical

theorem Diagram.cubic_spec (D : Diagram) (r : ℕ) :
    (D.cubic r).1.G.Connected ∧ (D.cubic r).1.G.IsRegularOfDegree 3 ∧
      r ≤ (D.cubic r).1.G.girth ∧
      (∃ B ρ : ℝ, WindowTransfer D.G (D.cubic r).1.G (D.cubic r).2 B ρ) ∧
      ∀ (F : Coeff) (d : ℕ), 0 < d →
        optimum F (D.cubic r).1.G.Adj d 0 = (D.cubic r).2 + optimum F D.G.Adj d 0 := by
  let k := max r 3
  have hk : 3 ≤ k := le_max_right _ _
  obtain ⟨hc,hd,hg,b,s,h₁⟩ := paths_spec D (show 0 < k by omega)
  obtain ⟨hu,hv,hw,c,t,h₂⟩ := seal_spec (D.paths k) hk hc hd hg
  have ht := compose_window h₁ h₂
  refine ⟨hu,hv,(le_max_left _ _).trans hw,⟨_,_,ht⟩,?_⟩
  intro F d h
  exact (window_value ht F h).trans (add_comm _ _)

end BoundaryDomains.CodeGraph
