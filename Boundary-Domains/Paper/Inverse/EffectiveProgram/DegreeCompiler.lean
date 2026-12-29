import Paper.Inverse.EffectiveProgram.CodedEndpoints
import Statement.Inverse.EffectiveProgram.DegreeOutput
import Paper.Inverse.Neutral.NeutralProgram
import Paper.Inverse.EffectiveSwitch.InputLayers
import Paper.Inverse.EffectiveLayers.LayerAlgorithm

/-! # The finite assembly preserves both costs and the dimension law -/

namespace BoundaryDomains.CodeGraph

open Program Real Filter Topology

theorem assemble_spec (siegel : Factor.SiegelFourSquares)
    {A B : Input} {u v : ℝ} (hu : ∀ F, best F A.expr 0=u) (hv : ∀ F, best F B.expr 0=v)
    {α : ℚ} (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    let Z := assemble A B α r
    Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
    strict .rational Z.1.G.Adj = Z.2-u-v ∧ strict .complex Z.1.G.Adj = Z.2-v ∧
    (∀ F, soft F Z.1.G.Adj = Z.2) ∧
    (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F Z.1.G.Adj d 0 ≤ strict F Z.1.G.Adj-1/d) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      envelope F Z.1.G.Adj z = Z.2 ∧ ∃ d, Minimum F Z.1.G.Adj z Z.2 d ∧
        c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ)) := by
  obtain ⟨hq,hp,he⟩ := Clock.clock_parameters ha hb
  let L : Clock.Curve := ⟨(1-α).den,(1-α).num.toNat,hq,hp⟩
  obtain ⟨_,_,hA⟩ := (A.arithmetic.build_spec siegel).1
  obtain ⟨_,_,hB⟩ := (B.limiting.build_spec siegel).1
  obtain ⟨_,_,hC⟩ := ((clockInput α).build_spec siegel).1
  have hg := A.arithmetic_layer L hu hA
  have hh := B.limiting_layer L hv hB
  have hi := Diagram.layers_spec (D₃:=(clockInput α).diagram) hg hh hC r
  rw [show Clock.exponent L.p L.q = (α:ℝ) from he] at hi
  exact hi

end BoundaryDomains.CodeGraph
