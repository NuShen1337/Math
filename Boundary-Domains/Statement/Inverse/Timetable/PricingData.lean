import Statement.Inverse.Timetable.TimetableData
import Statement.Inverse.Processor.SignalData

/-! # A rational discount fixed before the list starts printing -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

def factor (k : ℕ) : ℚ := 1/((k:ℚ)+1)

def radix (k : ℕ) : ℕ := 2*(k+1)^2

def payout (s : ℝ) (T : ℕ → ℕ) (u : ℕ → ℝ) (i : ℕ) := weightAt s (T i)*u i

def proceeds (s : ℝ) (T : ℕ → ℕ) (u : ℕ → ℝ) := ∑' i, payout s T u i

def tariff (s : ℝ) (T : ℕ → ℕ) (u : ℕ → ℝ) := 2+1/(2-s^2)-proceeds s T u

variable [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]

def unitPrice (C : Machine Q K) (a : Q × Bool → Op V) := factor (speed C a)

def device (C : Machine Q K) (a : Q × Bool → Op V) :=
  program (engine C a) (unitPrice C a) (speed C a)

end BoundaryDomains.Controller
