import Statement.Foundations.RealInput.BinaryDecision
import Paper.Inverse.SeriesGraph.UniversalSeries
import Paper.Inverse.SeriesDegrees.SeriesEvaluation
import Paper.Inverse.SeriesDegrees.SeriesCollapse
import Theoretical.Inverse.SeriesDegrees.PositiveList

/-! # A single cubic graph for both degree questions and both completeness criteria -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

theorem universal_reading (siegel : Factor.SiegelFourSquares)
    (hm : MIPHalting) (hn : MNYCompression) (hr : RealInput.Ordinary) (k : ℕ) :
    ∃ U : Graph, U.G.Connected ∧ U.G.IsRegularOfDegree 3 ∧ k ≤ U.G.girth ∧
      (∀ X, Reads X U.A ↔ Run X jump) ∧
      (∀ X, Measures X Graph.a ↔ Reads X U.A ∧ Reads X U.a) ∧
      (Reads jump U.a ↔ CompletePiTwo Equality) ∧
      (Reads jump U.a ↔ CompletePiTwo Perfect) := by
  obtain ⟨U,m,ρ,T,ht,hg,hd,hk,hs⟩ :=
    Controller.universal_series siegel positiveList_run positiveList_size k
  have he := series_evaluation hm hr positiveList_run positiveList_complete ht hs
  have he' := series_collapse hn hr positiveList_run positiveList_complete ht hs
  exact ⟨U,hg,hd,hk,he.1,he.2,he'⟩

end BoundaryDomains.Discount
