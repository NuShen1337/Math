import Statement.Foundations.Experiments.GameData
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Rewards restricted to a summand of a commuting table -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Classical

variable {V : Type*} [Fintype V] {d : ℕ}

/-- The unnormalized contribution at price one. A directed test charges
its second endpoint. Summing over summands recovers the full reward. -/
def contribution (E : V → V → Prop) (P : Table V d) (D : Square d) : ℝ :=
  ∑ v, ((P v * D).trace.re - ∑ u, if E u v then (P u * (P v * D)).trace.re else 0)

def commutingRewards (E : V → V → Prop) (l : ℝ) : Set ℝ :=
  {s | ∃ d : ℕ, 0 < d ∧ ∃ P : Table V d, (∀ v, IsProjection (P v)) ∧
    (∀ u v, Commute (P u) (P v)) ∧ score P - l * traceError E P = s}

def commutingScores (F : Coeff) (E : V → V → Prop) (d : ℕ) : Set ℝ :=
  {s | ∃ P : Table V d, Fits F E 0 P ∧ (∀ u v, Commute (P u) (P v)) ∧ score P = s}

end BoundaryDomains
