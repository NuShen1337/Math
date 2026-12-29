import Statement.Bounds.Congruence.OrbitData

/-! # Rotations whose rational trace has a prime denominator -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

def suitable (p : ℕ) (q : ℝ) : Prop :=
  0 < q ∧ localAt p (2/(1+q)) ∧
    ∃ z : ℤ, ¬(p:ℤ) ∣ z ∧ (p:ℝ)*(2*(2/(1+q)-1)) = z

def maximizes (p m : ℕ) (e y : Fin s → ℝ) : Prop :=
  ∀ A ∈ level p m s, e ⬝ᵥ (A *ᵥ y) ≤ e ⬝ᵥ y

end BoundaryDomains.Bounds.Congruence
