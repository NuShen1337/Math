import Statement.Inverse.Programs.ProgramData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Replacing each vertex by a clique of slots -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

def fiber (G : V → V → Prop) (W : Type) (a b : V × W) : Prop :=
  G a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)

def along (H : W → W → Prop) (V : Type) (a b : V × W) : Prop := fiber H V a.swap b.swap

def distortion (W : Type) [Fintype W] : ℝ :=
  2*(Fintype.card W:ℝ)^2 + ((Fintype.card W:ℝ)^2 + 2*(Fintype.card W:ℝ)^2 * Fintype.card W)

def leakage (V W : Type) [Fintype V] [Fintype W] : ℝ :=
  Fintype.card V * (2*(Fintype.card W:ℝ)^2)

end BoundaryDomains.Minimum
