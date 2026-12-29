import Statement.Inverse.Timetable.PayoutData
import Statement.Inverse.CounterPath.StateTuple

/-! # A witness for one complete segment at a chosen tolerance -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

structure Realizes (F : Coeff) (f : ℕ → Op V) (n l : ℕ) (s r z : ℝ)
    (g : Core → Square d) : Prop where
  defect : ∀ i, defectAt g i=0
  boxes : ∀ j ≤ l, ∀ i, InBox F (walk f n g j i)
  test : ∀ j ≤ l, ‖computed f n g j‖ ≤ s
  field : Entries F (earned f n g l)
  proj : IsProjection (earned f n g l)
  read : z-r ≤ ((earned f n g l).rank:ℝ)/d

def Supplies (F : Coeff) (f : ℕ → Op V) (T : ℕ → ℕ) (u : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ i (r : ℝ), 0 < r → ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, 0 < d → m ∣ d →
    ∃ g : Core → Square d, Realizes F f (start T i) (duration T i) s r (u i) g

def exhibitAt (f : ℕ → Op V) (T : ℕ → ℕ) (g : ℕ → Core → Square d) (j : ℕ) :=
  evidence f (start T (epoch T j)) (g (epoch T j)) (j-start T (epoch T j))

end BoundaryDomains.Controller
