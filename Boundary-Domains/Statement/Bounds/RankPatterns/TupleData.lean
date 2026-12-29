import Statement.Foundations.Experiments.Model

/-! # Attainable rank tuples at a fixed physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

def feasible (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) : Set (V → ℕ) :=
  {r | ∃ P : Table V d, Fits F E z P ∧ ∀ i, (P i).rank = r i}

def windows (F : Coeff) (E : V → V → Prop) (d : ℕ) (r : V → ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ r ∈ feasible F E d z}

def threshold (F : Coeff) (E : V → V → Prop) (d : ℕ) (r : V → ℕ) : ℝ :=
  sInf (windows F E d r)

def weighted [Fintype V] (r : V → ℕ) (a : V → ℝ) := ∑ i, a i * (r i:ℝ)

def support [Fintype V] (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) (a : V → ℝ) :=
  sSup ((fun r => weighted r a) '' feasible F E d z)

end BoundaryDomains.Bounds.Patterns
