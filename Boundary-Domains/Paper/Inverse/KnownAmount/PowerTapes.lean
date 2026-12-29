import Statement.Inverse.KnownAmount.RateOutput
import Paper.Inverse.RateGraph.SlackGraph
import Paper.Inverse.EffectiveProgram.CodedEndpoints
import Paper.Inverse.EffectiveCubic.CubicAlgorithm

/-! # Both dimension laws on the outputs of the finite graph algorithm -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Rates
open scoped Classical

theorem rateGraph_law (siegel : Factor.SiegelFourSquares) (u : Bool)
    {s : ℚ} (hs : 0 < s) (g : ℕ) :
    let Z := rateGraph u s g
    Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ g ≤ Z.1.G.girth ∧
      Law Z.1.G Z.2 (size u s) := by
  have hp : 0 < s.num := Rat.num_pos.mpr hs
  have hh : 0 < s.num.toNat := by omega
  have he : (s:ℝ) = (s.num.toNat:ℝ)/s.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hp.le).symm
  obtain ⟨_,_,hA⟩ := ((rateProgram u s).build_spec siegel).1
  obtain ⟨hc,hd,hg,⟨_,_,ht⟩,_⟩ := (rateProgram u s).diagram.cubic_spec g
  refine ⟨hc,hd,hg,?_⟩
  rw [he]
  exact joint_law (u := u) hh s.den_pos hA ht

theorem rate_outputs (siegel : Factor.SiegelFourSquares) {s : ℚ} (hs : 0 < s) (g : ℕ) :
    let X := rateGraph false s g
    let Y := rateGraph true s g
    (X.1.G.Connected ∧ X.1.G.IsRegularOfDegree 3 ∧ g ≤ X.1.G.girth ∧
      Law X.1.G X.2 (fun z => (1/z)^(s:ℝ))) ∧
    (Y.1.G.Connected ∧ Y.1.G.IsRegularOfDegree 3 ∧ g ≤ Y.1.G.girth ∧
      Law Y.1.G Y.2 (fun z => (Real.log (1/z))^(s:ℝ))) :=
  ⟨rateGraph_law siegel false hs g,rateGraph_law siegel true hs g⟩

end BoundaryDomains.CodeGraph
