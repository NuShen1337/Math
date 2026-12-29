import Statement.Foundations.Groups.GroupData
import Statement.Foundations.Reader.JointData

/-! # Signed commutation and averaging under one generator -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

def phase (s : Bool) : ℂ := if s then -1 else 1

def residual (s : Bool) (A B : Square d) : Square d := A*B - phase s • (B*A)

def twist (s : Bool) (A B : Square d) : Square d := phase s • (A*B*A)

def mean (s : Bool) (A B : Square d) : Square d := (1/2:ℂ) • (B + twist s A B)

def noise (s : Bool) (A B : Square d) : Square d := (1/2:ℂ) • (B - twist s A B)

def sgn (a : ℝ) : ℝ := if a < 0 then -1 else 1

structure Approx (σ : V → V → Bool) (δ : ℝ) (X : Table V d) : Prop where
  signs : ∀ i, Symmetry 1 (X i)
  bound : ∀ i j, ‖residual (σ i j) (X i) (X j)‖ ≤ δ

def FixedAt (σ : V → V → Bool) (X : Table V d) (i : V) : Prop :=
  ∀ j, X i * X j = phase (σ i j) • (X j * X i)

end BoundaryDomains.Pauli
