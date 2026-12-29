import Statement.Inverse.AlgebraicInput.IsolatingCodes

/-! # Semantics of a rational polynomial and an isolating interval -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

def poly (a : Coefs) : ℚ[X] := ∑ i : Fin a.1, C (a.2 i) * X^i.val

def substitute (A : Data) (m k : ℕ) : ℚ[X] :=
  (poly A.p).comp ((X+C (k:ℚ)) * C (m:ℚ)⁻¹)

def interval (c : Test) : Program.IntervalTest :=
  ⟨c.l,c.h,C (scale c.q)⁻¹ * poly c.q⟩

structure Defines (A : Data) (x : ℝ) : Prop where
  inside : (A.lo : ℝ) ≤ x ∧ x ≤ A.hi
  root : aeval x (poly A.p) = 0
  unique : ∀ y : ℝ, A.lo ≤ y → y ≤ A.hi → aeval y (poly A.p) = 0 → y = x

structure Interior (A : Data) (x : ℝ) : Prop extends Defines A x where
  left : (A.lo : ℝ) < x
  right : x < A.hi

end BoundaryDomains.Isolator
