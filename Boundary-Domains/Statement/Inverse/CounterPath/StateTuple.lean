import Statement.Inverse.Counter.PacketData
import Statement.Inverse.StackClock.WindowData

/-! # Extending a data stream by its exact control states -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

def implement [DecidableEq Q] (v : State Q K) (g : V → R) : Panel Q K V → R
  | .inl i => scalar (stateValue v i)
  | .inr (.inl i) => scalar (lamp (bit (v.2 i)))
  | .inr (.inr (.inl i)) => scalar (slackValue (v.2 i))
  | .inr (.inr (.inr i)) => g i

variable [DecidableEq Q] [DecidableEq K]

def follow (C : Machine Q K) (f : ℕ → V → R) (t : ℕ) := implement (C.state t) (f t)

def stopped (C : Machine Q K) (f : ℕ → V → R) (n t : ℕ) : Panel Q K V → R :=
  if t<n then follow C f t else fun _ => 0

open scoped Matrix.Norms.L2Operator

structure Path (F : Coeff) (C : Machine Q K) (T : TableCode Q V J) (v : V)
    (u : ℕ → ℝ) (n : ℕ) (s r : ℝ) {d : ℕ} (f : ℕ → Table V d) : Prop where
  boxes : ∀ t < n, ∀ i, InBox F (f t i)
  run : ∀ t, t+1<n → ∀ j, ‖value (combine (f t) (f (t+1))) (T (C.line t) j)‖ ≤ s
  proj : ∀ t < n, IsProjection (f t v)
  read : ∀ t < n, u t-r ≤ ((f t v).rank:ℝ)/d

end BoundaryDomains.Controller
