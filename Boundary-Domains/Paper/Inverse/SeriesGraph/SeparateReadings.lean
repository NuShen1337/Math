import Paper.Inverse.SeriesGraph.UniversalSeries
import Paper.Inverse.SeriesDegrees.SeriesEvaluation
import Paper.Inverse.SeriesDegrees.SeriesCollapse

/-! # Construction with the individual hypotheses of each evaluation corollary -/

noncomputable section
namespace BoundaryDomains.Discount

open Finset Filter Topology
open scoped Classical ComplexOrder

open Effective Controller

variable {L : ℕ → Graph}

theorem evaluation_graph (siegel : Factor.SiegelFourSquares) (hm : MIPHalting)
    (hr : RealInput.Ordinary) (hl : Run Zero L) (hs : ∀ i, 0 < (L i).n)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (k : ℕ) :
    ∃ (U : Graph) (m : ℕ) (ρ : ℚ) (T : ℕ → ℕ), Run Zero T ∧
      U.G.Connected ∧ U.G.IsRegularOfDegree 3 ∧ k ≤ U.G.girth ∧ OneSeries U.G m ρ T L ∧
      (∀ X, Reads X U.A ↔ Run X jump) ∧
      ∀ X, Measures X Graph.a ↔ Reads X U.A ∧ Reads X U.a := by
  obtain ⟨U,m,ρ,T,ht,hg,hd,hk,hu⟩ := universal_series siegel hl hs k
  exact ⟨U,m,ρ,T,ht,hg,hd,hk,hu,series_evaluation hm hr hl hc ht hu⟩

theorem criteria_graph (siegel : Factor.SiegelFourSquares) (hn : MNYCompression)
    (hr : RealInput.Ordinary) (hl : Run Zero L) (hs : ∀ i, 0 < (L i).n)
    (hc : ∀ G : Graph, 0 < G.n → ∃ i, L i = G) (k : ℕ) :
    ∃ (U : Graph) (m : ℕ) (ρ : ℚ) (T : ℕ → ℕ), Run Zero T ∧
      U.G.Connected ∧ U.G.IsRegularOfDegree 3 ∧ k ≤ U.G.girth ∧ OneSeries U.G m ρ T L ∧
      (Reads jump U.a ↔ CompletePiTwo Equality) ∧ (Reads jump U.a ↔ CompletePiTwo Perfect) := by
  obtain ⟨U,m,ρ,T,ht,hg,hd,hk,hu⟩ := universal_series siegel hl hs k
  exact ⟨U,m,ρ,T,ht,hg,hd,hk,hu,series_collapse hn hr hl hc ht hu⟩

end BoundaryDomains.Discount
