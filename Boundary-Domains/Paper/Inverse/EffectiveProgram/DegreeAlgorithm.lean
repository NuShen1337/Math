import Paper.Inverse.EffectiveProgram.DegreeCompiler
import Paper.Inverse.EffectiveProgram.IndependentInput

/-! # The graph and the integer are uniform in both indices, exponent and girth -/

namespace BoundaryDomains.CodeGraph

open Counter Discount Program Real Filter Topology Effective

theorem degree_algorithm (siegel : Factor.SiegelFourSquares) (hm : MIPHalting) :
    ∃ P : Template, ∀ (e f : ℕ) (α : ℚ), 0 < α → α < 1 → ∀ r : ℕ,
      let Z := degreeGraph P e f α r
      ∃ u v : ℝ, Price (listed e) u ∧ Price (listed f) v ∧
        Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
        strict .rational Z.1.G.Adj = Z.2-u-v ∧ strict .complex Z.1.G.Adj = Z.2-v ∧
        (∀ F, soft F Z.1.G.Adj = Z.2) ∧
        (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F Z.1.G.Adj d 0 ≤ strict F Z.1.G.Adj-1/d) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
          envelope F Z.1.G.Adj z = Z.2 ∧ ∃ d, Minimum F Z.1.G.Adj z Z.2 d ∧
            c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ)) := by
  obtain ⟨P,hP⟩ := all_inputs siegel hm
  refine ⟨P,fun e f α ha hb r => ?_⟩
  obtain ⟨u,_,hu,_,hA⟩ := hP e
  obtain ⟨v,_,hv,_,hB⟩ := hP f
  exact ⟨u,v,hu,hv,assemble_spec (A:=tape (P.atIndex e) false)
    (B:=tape (P.atIndex f) false) siegel hA hB ha hb r⟩

end BoundaryDomains.CodeGraph
