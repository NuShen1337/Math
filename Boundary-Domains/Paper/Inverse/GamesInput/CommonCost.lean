import Paper.Inverse.GamesInput.SupplyGame
import Paper.Inverse.GamesInput.FailureBound
import Paper.Inverse.Timetable.SeriesPrice

/-! # A common strict price in every coefficient field from one game tape -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem common_cost (siegel : Factor.SiegelFourSquares) (h : GamePrint (output C a) T L)
    (hc : ∀ i, (L i).Decides (b i)) (F : Coeff) :
    best F (device C (emit false a)) 0 =
      tariff (unitPrice C (emit false a)) T (payments L b) := by
  apply printed_exact (C:=C) (a:=emit false a) siegel (h.dates.dated false)
    (payments_unit _ _) (h.supply hc F)
  exact fun _ hd _ ht S _ => h.finite hc hd ht S

end BoundaryDomains.Controller
