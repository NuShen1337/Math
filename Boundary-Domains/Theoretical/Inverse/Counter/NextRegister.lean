import Theoretical.Inverse.Counter.CounterValue
import Statement.Inverse.Counter.ControlData

/-! # A single queried counter controls the instruction and its scalar gain -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [DecidableEq K]

theorem Machine.gain_eq (C : Machine Q K) (v : State Q K) (i : K) :
    C.gain (C.active v) i*dyad (v.2 i)=dyad ((C.step v).2 i) := by
  by_cases he : i=C.ask v.1
  · subst i
    simp only [Machine.step,Machine.gain,Machine.active,↓reduceIte,motion_mul]
  · simp only [Machine.step,Machine.gain,Machine.active,he,↓reduceIte,one_mul]

theorem Machine.gain_at (C : Machine Q K) (t : ℕ) (i : K) :
    C.gain (C.line t) i*dyad ((C.state t).2 i)=dyad ((C.state (t+1)).2 i) :=
  C.gain_eq _ i

theorem Machine.target_at (C : Machine Q K) (t : ℕ) :
    C.target (C.line t)=(C.state (t+1)).1 := by rfl

end BoundaryDomains.Controller
