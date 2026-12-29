import Theoretical.Inverse.Timetable.EstimateAll
import Theoretical.Inverse.Processor.RationalPolar
import Paper.Inverse.ClockProgram.MatrixLedger

/-! # A finite order lower bound from tests on stationary matrices -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Op V} {T : ℕ → ℕ}

theorem matrix_run (hh : Dated (schedule C a) T) (hu : UnitStream u)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1) (hs : ratio p * speed C a ≤ 1/2)
    (h : ∀ d, 0 < d → ∀ D : Scale (Square d), D.tr=matrixTr d →
      ∀ S : Subring (Square d), (∀ X, X ∈ S ↔ Entries F X) → Reads D S (schedule C a) T u) :
    2+debit p (stream T u) ≤ best F (program (engine C a) p (speed C a)) 0 := by
  apply strict_lower (hu.sparse T) hp hp' (speed_le C a) hs
  intro d hd D ht Z hZ r hr hz
  obtain ⟨L,hL,hpL,he⟩ := repair_subring D F
  exact scheduled_bound hz hr hL hpL (fun t i => (he _).mpr (hZ t i)) hh (h d hd D ht L he)

end BoundaryDomains.Controller
