import Statement.Foundations.Saturation.ArenaStrategy
import Statement.Bounds.Geometry.Definitions

/-! # Rejected amplitudes for a vectorized bipartite state -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Bounds

/-- The state T can be scaled by any nonzero complex scalar. With row and
column indices for the two players, the joint amplitude is A T Bᵀ. -/
def Arena.amplitude (G : Arena m n) (M N : Strategy m n d) (T : Square d)
    (x y : Fin m) (a b : Fin n) : ℝ :=
  if G.bad x y a b then energy (M x a * T * (N y b)ᵀ) else 0

def Arena.vectorLoss (G : Arena m n) (M N : Strategy m n d) (T : Square d) : ℝ :=
  (∑ x, ∑ y, (G.weight x y:ℝ) * ∑ a, ∑ b, G.amplitude M N T x y a b) / energy T

end BoundaryDomains.Saturation
