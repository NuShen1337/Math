import Statement.Bounds.Geometry.Definitions

/-! # The three error estimates in Volume II, Section 16

The dimension used to normalize the loss is independent of the shape of
the matrix. The first two inequalities are written after squaring.
-/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Finset Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

inductive Kind where
  | rank
  | frobenius
  | separate
  deriving DecidableEq, Repr

def fraction (g : Kind) (z δ : ℝ) :=
  match g with
  | .rank | .frobenius => (z + Real.sqrt δ)^2
  | .separate => δ

def weight (g : Kind) (d : ℕ) (z δ L : ℝ) := (d:ℝ) * L^2 * fraction g z δ

def Estimate {m n : ℕ} (g : Kind) (d : ℕ) (z δ L : ℝ) (X : Block ℂ m n) : Prop :=
  match g with
  | .rank => (X.rank:ℝ) ≤ weight g d z δ L
  | .frobenius => energy X ≤ weight g d z δ L
  | .separate => ∃ R : Block ℂ m n, ‖X-R‖ ≤ L*z ∧ (R.rank:ℝ) ≤ weight g d z δ L

end BoundaryDomains.Gauge
