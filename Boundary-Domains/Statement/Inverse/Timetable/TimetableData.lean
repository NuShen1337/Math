import Statement.Inverse.Processor.RunTerms
import Statement.Inverse.Discount.DiscountData

/-! # Disjoint segments on an unbounded sequence of payment dates -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

def start (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => T i+1

def duration (T : ℕ → ℕ) (i : ℕ) := T i - start T i

def epoch (T : ℕ → ℕ) (t : ℕ) := sInf {i | t ≤ T i}

def stream (T : ℕ → ℕ) (u : ℕ → ℝ) (t : ℕ) :=
  if t=T (epoch T t) then u (epoch T t) else 0

structure Dated (f : ℕ → Op V) (T : ℕ → ℕ) : Prop where
  inc : StrictMono T
  segment : ∀ i, Segment f (start T i) (duration T i)

end BoundaryDomains.Controller
