import Statement.Inverse.Counter.CounterTests

/-! # A scalar register and its simultaneous target values -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

def scalar (q : ℚ) : R := algebraMap ℂ R (q:ℂ)

def Accurate [DecidableEq Q] (D : Scale R) (x : ℝ) (v : State Q K) (g : Panel Q K V → R) : Prop :=
  ∀ i, D.Close x (g (register i)) (scalar (stateValue v i))

def Seen [DecidableEq K] (D : Scale R) (C : Machine Q K) (T : TableCode Q V J)
    (x : ℝ) (f : ℕ → V → R) : Prop :=
  ∀ t j, D.rk (value (combine (f t) (f (t+1))) (T (C.line t) j)) ≤ growth t*x

end BoundaryDomains.Controller
