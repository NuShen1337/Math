import Statement.Bounds.FlowLimits.Observation

/-! # The set of dimensions passing a fixed observation threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

def observing (E : V → V → Prop) (T x : ℝ) : Set ℕ :=
  {d | ∃ v : Run E, v.order = d ∧ x ≤ v.reading T}

def leastOrder (E : V → V → Prop) (T x : ℝ) : ℕ :=
  sInf (observing E T x)

def delay (a η : ℝ) := 2 * Real.log (Real.log (1/η)) / (a*η)

def probeWindow (a η : ℝ) := 2 / Real.exp (2 * Real.log (Real.log (1/η)) / a)

end BoundaryDomains.Bounds.Flow
