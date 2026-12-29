import Paper.Inverse.EffectiveProgram.CodedEndpoints
import Statement.Inverse.EffectiveProgram.SeriesOutput
import Paper.Inverse.DiagramInput.SeriesAccounts
import Theoretical.Inverse.SeriesGraph.RatesOfTape
import Theoretical.Inverse.PrintedWords.EffectiveDates

/-! # A single graph construction valid for every finite printer -/

namespace BoundaryDomains.CodeGraph

open Controller Counter Program Effective Filter

theorem series_spec (siegel : Factor.SiegelFourSquares)
    {L : ℕ → Graph} {p : Cmd} {T : ℕ → ℕ} (h : GraphPrint (printer p) T L) (r : ℕ) :
    Run Zero T ∧ (seriesGraph p r).1.G.Connected ∧
      (seriesGraph p r).1.G.IsRegularOfDegree 3 ∧ r ≤ (seriesGraph p r).1.G.girth ∧
      OneSeries (seriesGraph p r).1.G (seriesGraph p r).2 (discount p true) T L := by
  let := memoryEncoding p
  let := Encodable.decidableEqOfEncodable (CPU p)
  let C := Counter.engine p
  let a := tag p
  have hr := dates_computable h.dates (end_computable C a)
  obtain ⟨ht,hd,hg,he⟩ := (tape p true).cubic_values siegel r
  let q := unitPrice C (emit true a)
  obtain ⟨hp,hq,_⟩ := price_ok C (emit true a)
  have hq₀ : 0 < q := by exact_mod_cast hp
  have hq₁ : q < 1 := by exact_mod_cast hq
  refine ⟨hr,ht,hd,hg,sq_pos_of_pos hq₀,pow_lt_one₀ hq₀.le hq₁ (by decide),
    h.dates.inc,h.size,?_,fun χ hx _ _ hk => weight_tail h.dates.inc h.size hp hq χ hx hk⟩
  unfold discount
  rw [series_eq,series_eq,series_eq]
  have hx (F : Coeff) := graph_exact (C:=C) (a:=a) siegel h F
  have hy := graph_limit (C:=C) (a:=a) siegel h (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  exact ⟨he.arithmetic.trans (congrArg (fun x => ((seriesGraph p r).2 : ℝ)-x) (hx .rational)),
    he.analytic.trans (congrArg (fun x => ((seriesGraph p r).2 : ℝ)-x) (hx .complex)),
    he.limiting.trans (congrArg (fun x => ((seriesGraph p r).2 : ℝ)-x) hy)⟩

end BoundaryDomains.CodeGraph
