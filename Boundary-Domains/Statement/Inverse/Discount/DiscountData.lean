import Statement.Inverse.Pullback.SplitData
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Time weights and the price of a missing reward -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def ratio (s : ℝ) := s^2/2

def weightAt (s : ℝ) (t : ℕ) := ratio s ^ t / 2

def series (s : ℝ) (u : ℕ → ℝ) := ∑' t, weightAt s t * u t

def debit (s : ℝ) (u : ℕ → ℝ) := series s (fun t => 1-u t)

def UnitStream (u : ℕ → ℝ) : Prop := ∀ t, 0 ≤ u t ∧ u t ≤ 1

end BoundaryDomains.Controller
