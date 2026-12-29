import Statement.Bounds.Flow.LiftData
import Statement.Bounds.Geometry.Definitions
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The rotating projections, their mass and normalized trace -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V]

def mass (Q : Table V d) := ∑ i, Q i

def orbit (P U : Table V d) : Table V d := fun i => U i * P i * (U i)ᴴ

def spin (Q : Table V d) : Table V d := fun i =>
  (1/2:ℝ) • (Q i * mass Q - mass Q * Q i)

def turn (P U : Table V d) : Table V d := fun i => spin (orbit P U) i * U i

def velocity (Q : Table V d) : Table V d := fun i =>
  (-(1/2):ℝ) • (mass Q * Q i + Q i * mass Q - (2:ℝ) • (Q i * mass Q * Q i))

def frames (V : Type) (d : ℕ) : Set (Table V d) :=
  {U | ∀ i, (U i)ᴴ * U i = 1}

def IsPath (P : Table V d) (Q : ℝ → Table V d) : Prop :=
  Q 0 = P ∧ ∀ t ≥ 0, HasDerivAt Q (velocity (Q t)) t

def value (P Q : Table V d) : ℝ := (mass Q * mass Q).trace.re / totalRank P

def dissipation (Q : Table V d) := ∑ i, energy ((1-Q i)*mass Q*Q i)

end BoundaryDomains.Bounds.Flow
