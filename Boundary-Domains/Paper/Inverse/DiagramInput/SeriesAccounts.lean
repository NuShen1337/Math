import Theoretical.Inverse.DiagramInput.StrictSupply
import Paper.Inverse.DiagramInput.FiniteLower
import Paper.Inverse.DiagramInput.ProductLower
import Paper.Inverse.Timetable.SeriesPrice

/-! # The same finite list realizes all three graph series -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Mark} {T : ℕ → ℕ} {L : ℕ → Effective.Graph}

theorem graph_exact (siegel : Factor.SiegelFourSquares)
    (h : GraphPrint (output C a) T L) (F : Coeff) :
    best F (device C (emit true a)) 0 = tariff (unitPrice C (emit true a)) T (density F L) := by
  apply printed_exact (C:=C) (a:=emit true a) siegel (h.dates.dated true) (h.strict_unit F) (h.strict_supply F)
  exact fun _ _ _ ht _ he => h.finite ht he

theorem graph_limit (siegel : Factor.SiegelFourSquares)
    (h : GraphPrint (output C a) T L) (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    limiting .complex (device C (emit true a)) = tariff (unitPrice C (emit true a)) T (capacity L) := by
  apply printed_limit (C:=C) (a:=emit true a) siegel (h.dates.dated true) h.soft_unit
    (fun _ hs => h.soft_supply hs) w hw
  exact fun _ ht => h.product hw ht

end BoundaryDomains.Controller
