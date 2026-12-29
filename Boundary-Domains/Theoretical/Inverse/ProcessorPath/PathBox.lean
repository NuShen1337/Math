import Theoretical.Inverse.ProcessorPath.StartValues
import Theoretical.Inverse.LayerPrice.AmplifyUnit
import Theoretical.Inverse.Timetable.TimesCover

/-! # Admissible entries and payment ranks throughout each segment -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {f : ℕ → Op V} {g : Core → Square d} {T : ℕ → ℕ} {l j i : ℕ} {z : ℝ}

theorem Realizes.bus_boxes (h : Realizes F f n l s r z g) (hf : Segment f n l)
    (hj : j ≤ l) (i : Bus V) : InBox F (evidence f n g j i) := by
  cases i with
  | some i => exact h.boxes _ hj i
  | none =>
    rcases hj.eq_or_lt with rfl|hlt
    · rw [hf.pays]; exact .proj h.proj h.field
    · rw [hf.unpaid g hlt]; exact .zero _

theorem Realizes.paid (hh : Dated f T)
    (h : Realizes F f (start T i) (duration T i) s r (u i) g)
    (hr : 0 ≤ r) (hj : j ≤ duration T i) :
    IsProjection (evidence f (start T i) g j none) ∧
    stream T u (start T i+j)-r ≤ ((evidence f (start T i) g j none).rank:ℝ)/d := by
  rcases hj.eq_or_lt with rfl|hlt
  · rw [(hh.segment i).pays,at_end hh.inc,stream_tick hh.inc]
    exact ⟨h.proj,h.read⟩
  · rw [(hh.segment i).unpaid g hlt,stream_inside hh.inc _ hlt]
    exact ⟨⟨by simp,by simp⟩,(sub_nonpos.mpr hr).trans (by positivity)⟩

theorem exhibit_eq (h : StrictMono T) (f : ℕ → Op V) (g : ℕ → Core → Square d)
    (hj : j ≤ duration T i) :
    exhibitAt f T g (start T i+j)=evidence f (start T i) (g i) j := by
  unfold exhibitAt
  rw [epoch_inside h hj,Nat.add_sub_cancel_left]

end BoundaryDomains.Controller
