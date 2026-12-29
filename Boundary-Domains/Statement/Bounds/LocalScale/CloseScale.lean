import Statement.Bounds.LocalMaps.MapProblem

/-! # Centering matrix and near-equilateral dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Matrix Finset Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {d m Δ s : ℕ} {Φ ε η : ℝ}
  {X : V → Block ℝ d 1}

def centerMatrix (V : Type) [Fintype V] : Matrix V V ℝ :=
  1 - (Fintype.card V:ℝ)⁻¹ • (Matrix.of fun _ _ => (1:ℝ))

def squaredTable (X : V → Block ℝ d 1) : Matrix V V ℝ :=
  Matrix.of fun i j => energy (X i-X j)

def closeOrder (Δ : ℕ) (Φ ε : ℝ) : ℕ :=
  ⌈((Δ:ℝ)+1)*(2+6*(Φ^2-1)/ε)⌉₊

end BoundaryDomains.Bounds.Local
