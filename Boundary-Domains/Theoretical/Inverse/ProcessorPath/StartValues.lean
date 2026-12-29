import Statement.Inverse.Timetable.SegmentData
import Theoretical.Inverse.Processor.EmitRead

/-! # The core survives every move and the paid amount is read only once -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {f : ℕ → Op V} {g : Core → Square d} {T : ℕ → ℕ} {l j i : ℕ} {z : ℝ}

theorem walk_core (f : ℕ → Op V) (n : ℕ) (g : Core → Square d) (j : ℕ) :
    core (walk f n g j)=g := by
  funext i
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem evidence_data (f : ℕ → Op V) (n : ℕ) (g : Core → Square d) (j : ℕ) :
    dataAt (evidence f n g j)=walk f n g j := by rfl

theorem Segment.pays (h : Segment f n l) (g : Core → Square d) :
    evidence f n g l none=earned f n g l := by
  simp only [evidence,Op.give,h.last,↓reduceIte,earned]

theorem Segment.unpaid (h : Segment f n l) (g : Core → Square d) (hj : j<l) :
    evidence f n g j none=0 := by
  simp only [evidence,Op.give,h.live j hj,Bool.false_eq_true,↓reduceIte,value_zero]

theorem Segment.seeded (h : Segment f n l) (g : Core → Square d) (Y : Table (Bus V) d)
    (hj : j ≤ l) (i : V) :
    value (combine (evidence f n g j) Y) (rules (f (n+j)) (.inr (.inl i)))=0 := by
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · rw [Nat.add_zero,eval_init _ _ _ _ h.starts]
    exact sub_self _
  · simp only [rules,h.rest j hj' hj,Bool.false_eq_true,↓reduceIte,value_zero]

end BoundaryDomains.Controller
