import Statement.Bounds.Congruence.LocalRing

/-! # A reflected product with one coordinate normal -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

def mirror (x : Fin s → ℝ) : Mat s := 1-(2/(x ⬝ᵥ x)) • vecMulVec x x

def basis (i : Fin s) : Fin s → ℝ := Pi.single i 1

def turn (e w : Fin s → ℝ) : Mat s := mirror (e+w) * mirror e

def pulse (A : Mat s) (e : Fin s → ℝ) (n : ℕ) : ℝ := e ⬝ᵥ (A^n *ᵥ e)

def normal (x : Fin s → ℝ) := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

end BoundaryDomains.Bounds.Congruence
