import Paper.Inverse.EffectiveProgram.OnePrinter
import Theoretical.Inverse.IndexedGraph.GraphUniform
import Theoretical.Inverse.EffectiveDates.TimestampRun
import Theoretical.Inverse.EffectiveDates.PaymentDates

/-! # Computing all the dates from the same program as the graph -/

namespace BoundaryDomains.CodeGraph

open Counter Controller Effective

theorem printer_readings (siegel : Factor.SiegelFourSquares)
    {L : ℕ → Graph} {p : Cmd} {T : ℕ → ℕ} (h : GraphPrint (printer p) T L) (r : ℕ) :
    let Z := seriesGraph p r
    Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
      ∃ hh : KeepsPrinting p, Run Zero (timestamp p hh) ∧
        OneSeries Z.1.G Z.2 (discount p true) (timestamp p hh) L := by
  obtain ⟨_,ht,hd,hg,ha⟩ := series_spec siegel h r
  have h₀ := printed_forever h.dates
  exact ⟨ht,hd,hg,h₀,timestamp_run h₀,(timestamp_eq h₀ h.dates).symm ▸ ha⟩

end BoundaryDomains.CodeGraph
