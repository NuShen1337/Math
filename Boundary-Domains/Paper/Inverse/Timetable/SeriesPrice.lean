import Paper.Inverse.Timetable.PrintedProgram
import Paper.Inverse.Timetable.FactorRun
import Paper.Inverse.Timetable.MatrixRun
import Theoretical.Inverse.Timetable.DiscountFactor
import Theoretical.Inverse.Timetable.PayoutTail

/-! # Strict and limiting prices for the same printed instructions -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Op V} {T : ℕ → ℕ}

theorem printed_exact (siegel : Factor.SiegelFourSquares)
    (hh : Dated (schedule C a) T) (hu : UnitStream u)
    (hs : Supplies F (schedule C a) T u 0)
    (h : ∀ d, 0 < d → ∀ D : Scale (Square d), D.tr=matrixTr d →
      ∀ S : Subring (Square d), (∀ X, X ∈ S ↔ Entries F X) → Reads D S (schedule C a) T u) :
    best F (device C a) 0 = tariff (unitPrice C a) T u := by
  obtain ⟨hp,hp',hk⟩ := price_ok C a
  rw [hu.tariff_eq hh.inc hp hp']
  exact le_antisymm (printed_upper siegel hh hu le_rfl hp hp' hs) (matrix_run hh hu hp hp' hk h)

theorem printed_limit (siegel : Factor.SiegelFourSquares)
    (hh : Dated (schedule C a) T) (hu : UnitStream u)
    (hs : ∀ s : ℝ, 0 < s → Supplies .complex (schedule C a) T u s)
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (h : ∀ D : Scale (Tracial.Product w), (∀ A, D.tr A=(Tracial.tau w A).re) →
      Reads D ⊤ (schedule C a) T u) :
    limiting .complex (device C a) = tariff (unitPrice C a) T u := by
  obtain ⟨hp,hp',hk⟩ := price_ok C a
  rw [hu.tariff_eq hh.inc hp hp']
  refine le_antisymm (Program.limiting_le ?_) (factor_run hh hu hp hp' hk w hw h)
  exact fun s hs' => printed_upper siegel hh hu hs'.le hp hp' (hs s hs')

end BoundaryDomains.Controller
