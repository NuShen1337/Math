import Statement.Inverse.StackClock.NewStackData
import Statement.Inverse.ClockProgram.RegisterFacts
import Statement.Inverse.LayerPrice.LayerData

/-! # A finite path and the clock assignment recording it -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

structure Window (F : Coeff) (M : Local V I J) (u : ℕ → ℝ)
    (n : ℕ) (s r : ℝ) (Z : ℕ → Table V d) : Prop where
  boxes : ∀ t < n, ∀ i, InBox F (Z t i)
  stop : ∀ i, Z n i = 0
  first : ∀ i, ‖value (Z 0) (M.first i)‖ ≤ s
  next : ∀ t, t+1<n → ∀ j, ‖value (combine (Z t) (Z (t+1))) (M.step j)‖ ≤ s
  proj : ∀ t < n, IsProjection (Z t M.pay)
  read : ∀ t < n, u t-r ≤ ((Z t M.pay).rank:ℝ)/d

def layout (W : Split (Square d)) (L : Table V d) (P X Y : Square d) : Table (Code V) d
  | .inl v => L v
  | .inr (.inl (false,i)) => W.head i
  | .inr (.inl (true,i)) => W.tail i
  | .inr (.inr (.inl false)) => W.H
  | .inr (.inr (.inl true)) => P
  | .inr (.inr (.inr false)) => X
  | .inr (.inr (.inr true)) => Y

def assembled (p : ℚ) (Z : ℕ → Table V d) (n : ℕ) (P X Y : Square (size d n)) :=
  layout (stack p d n) (fun j => levels (fun i => Z i j) n) P X Y

end BoundaryDomains.Controller
