import Paper.Inverse.DiagramInput.SeriesAccounts
import Paper.Inverse.SeriesGraph.CostedTable
import Theoretical.Inverse.SeriesGraph.RatesOfTape

/-! # One finite connected cubic graph for the entire graph tape -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Mark} {T : ℕ → ℕ} {L : ℕ → Effective.Graph}

theorem one_graph (siegel : Factor.SiegelFourSquares)
    (h : GraphPrint (output C a) T L) (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (U : SimpleGraph Y) (m : ℕ),
      U.Connected ∧ U.IsRegularOfDegree 3 ∧ r ≤ U.girth ∧
      OneSeries U m ((unitPrice C (emit true a))^2) T L := by
  obtain ⟨Y,fy,U,m,ht,hd,hg,he⟩ := cubic_prices siegel (device C (emit true a)) r
  let p := unitPrice C (emit true a)
  obtain ⟨hp,hq,_⟩ := price_ok C (emit true a)
  have hr : 0 < p := by exact_mod_cast hp
  have hu : p < 1 := by exact_mod_cast hq
  refine ⟨Y,fy,U,m,ht,hd,hg,by positivity,pow_lt_one₀ hr.le hu (by decide),
    h.dates.inc,h.size,?_,fun χ hx _ _ hk => weight_tail h.dates.inc h.size hp hq χ hx hk⟩
  rw [series_eq,series_eq,series_eq]
  rw [graph_exact siegel h .rational,graph_exact siegel h .complex,graph_limit siegel h w hw] at he
  exact he

end BoundaryDomains.Controller
