import Statement.Foundations.GamePerfect.VectorLoss

/-! # Tensor strategies in the product basis -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset Saturation Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n : ℕ} {G : Arena m n} {M N : Strategy m n d} {P Q : Square d}

/-- Coordinates of the tensor action on a state in the product basis. -/
def tensorAction (P Q T : Square d) : Square d :=
  fun i j => ∑ k, ∑ l, P i k * Q j l * T k l

def selfConsistent (M : Strategy m n d) (T : Square d) : Prop :=
  ∀ x a, tensorAction (M x a) 1 T = tensorAction 1 (M x a) T

/-- The acceptance probability on a unit vector, as an expectation of
the accepting tensor products. No projective synchrony is imposed. -/
def tensorSuccess (G : Arena m n) (M N : Strategy m n d) (T : Square d) : ℝ :=
  ∑ x, ∑ y, (G.weight x y : ℝ) * ∑ a, ∑ b,
    if G.bad x y a b then 0 else pair T (tensorAction (M x a) (N y b) T)

end BoundaryDomains.Effective
