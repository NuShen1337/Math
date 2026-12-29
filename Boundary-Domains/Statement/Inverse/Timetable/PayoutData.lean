import Statement.Inverse.Timetable.TimetableData
import Statement.Inverse.Processor.SignalData

/-! # A test on one stationary choice of the three input matrices -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

def Reads [Algebra ℂ R] (D : Scale R) (S : Subring R) (f : ℕ → Op V)
    (T : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ i g, Valid S g → ∀ y : ℝ, 0 ≤ y →
    (∀ j ≤ duration T i, D.rk (computed f (start T i) g j) ≤ y) →
    D.rk (earned f (start T i) g (duration T i)) ≤ u i+64^(T i+1)*y

end BoundaryDomains.Controller
