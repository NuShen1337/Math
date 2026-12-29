import Statement.Inverse.Compiler.GaugeData

/-! # Local losses before division by the physical order

In the separated estimate we retain the linear rank coefficient used in
Volume I, Section 22. It also gives the squared bound of Volume II for
coefficients at least one. The other case records squared Frobenius error.
-/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

inductive Method where
  | split
  | meanSquare

structure Allowance where
  method : Method
  z : ℝ
  loss : ℝ
  nonnegative : 0 ≤ z
  valid : 0 ≤ loss

def Allowance.charge (a : Allowance) (k : ℕ) : ℝ :=
  match a.method with
  | .split => k * a.loss
  | .meanSquare => (k:ℝ)^2 * a.loss

def small {m n : ℕ} (a : Allowance) (k : ℕ) (X : Block ℂ m n) : Prop :=
  match a.method with
  | .split => ∃ R : Block ℂ m n, ‖X-R‖ ≤ k*a.z ∧ (R.rank:ℝ) ≤ k*a.loss
  | .meanSquare => energy X ≤ (k:ℝ)^2 * a.loss

def Near {m n : ℕ} (a : Allowance) (k : ℕ) (X Y : Block ℂ m n) : Prop :=
  small a k (X-Y)

def localAllowance (g : Method) (d : ℕ) (z : ℝ) (hz : 0 ≤ z) (c : ℕ) : Allowance where
  method := g
  z := z
  loss := match g with
    | .split => c
    | .meanSquare => d*z^2+c
  nonnegative := hz
  valid := by cases g <;> simp only <;> positivity

end BoundaryDomains.Gauge
