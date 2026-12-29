import Statement.Inverse.ClockProgram.WireData
import Statement.Inverse.Discount.PriceData

/-! # Finite tests on current and consecutive configurations -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

def Prepared (D : Scale R) (X : V → R) : Prop :=
  ∀ v, Bound D 1 (X v) ∧ Bound D 1 (star (X v))

def Tested (D : Scale R) (M : Local V I J) (p : ℚ) (r : ℝ) (X : Code V → R) : Prop :=
  ∀ j, D.rk (value X (wiring M p j)) ≤ r

def Paired (X : Code V → R) :=
  combine (fun i => X (letter i)) (fun i => pull (split X).tail (X (letter i)))

structure Snapshot (D : Scale R) (M : Local V I J) (r : ℝ) (Z : ℕ → V → R) : Prop where
  first : ∀ i, D.rk (value (Z 0) (M.first i)) ≤ r
  step : ∀ t j, D.rk (value (combine (Z t) (Z (t+1))) (M.step j)) ≤
    (expense (M.step j)+2)*growth t*r

def wireCost [Fintype I] [Fintype V] [Fintype J] (D : Scale R)
    (M : Local V I J) (p : ℚ) (f : Code V → R) :=
  ∑ i, D.rk (value f (wiring M p i))

def recordCost (D : Scale R) (M : Local V I J) (f : Code V → R) :=
  ledger D (split f).H (f (letter M.pay)) (f coin) (f (token false)) (f (token true))

end BoundaryDomains.Controller
