import Statement.Bounds.Flow.FlowData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The ambient metric and the inverse Gram matrices on the column spaces -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V]

def directions (J : Square d) (u : Square d × Square d) : Square d × Square d :=
  ((1/2:ℝ) • (u.1 * J), (-(1/2):ℝ) • (J * u.2))

def metric (X : Square d) := X * Xᴴ

def volume (A : Square d) := Real.log ‖A.det‖

def compressed (M : Square d) (B : Block ℂ d k) := (Bᴴ * M⁻¹ * B)⁻¹

def average (P : Table V d) (Q : ℝ → Table V d) (T : ℝ) :=
  T⁻¹ * ∫ t in (0:ℝ)..T, value P (Q t)

structure Transport (Q : ℝ → Table V d) (X Y : ℝ → Square d) : Prop where
  start : X 0 = 1
  startInv : Y 0 = 1
  advance : ∀ t ≥ 0, HasDerivAt X ((1/2:ℝ) • (X t * mass (Q t))) t
  retreat : ∀ t ≥ 0, HasDerivAt Y ((-(1/2):ℝ) • (mass (Q t) * Y t)) t
  reciprocal : ∀ t ≥ 0, X t * Y t = 1

end BoundaryDomains.Bounds.Flow
