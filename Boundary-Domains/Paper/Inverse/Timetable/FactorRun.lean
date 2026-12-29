import Theoretical.Inverse.Timetable.EstimateAll
import Theoretical.Inverse.Processor.WitnessPolar
import Paper.Inverse.ClockProgram.RepresentationLower

/-! # A limiting lower bound from tests in the tracial product -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Op V} {T : ℕ → ℕ}

theorem factor_run (hh : Dated (schedule C a) T) (hu : UnitStream u)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1) (hs : ratio p * speed C a ≤ 1/2)
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (h : ∀ D : Scale (Tracial.Product w), (∀ A, D.tr A=(Tracial.tau w A).re) →
      Reads D ⊤ (schedule C a) T u) :
    2+debit p (stream T u) ≤ limiting .complex (program (engine C a) p (speed C a)) := by
  apply soft_lower (hu.sparse T) hp hp' (speed_le C a) hs w hw
  intro D ht Z r hr hz
  exact scheduled_bound hz hr ⟨fun _ _ => Subring.mem_top _⟩ (repairs_top D)
    (fun _ _ => Subring.mem_top _) hh (h D ht)

end BoundaryDomains.Controller
