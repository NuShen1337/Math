import Theoretical.Bounds.CongruenceSeries.RepeatProduct

/-! # Normalized energy at the enlarged order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem defect_repeat [Fintype V] (n : ℕ) (G : V → V → Prop) (Z : Cells V b k s) :
    defect G (fun v a => amplify n (Z v a)) = amplify n (defect G Z) := by
  simp only [defect, residue_repeat, cross_repeat, map_add, map_sum, amplify_mul, amplify_star]

theorem cells_repeat (n : ℕ) (D : Table (Letter V b k) s) :
    cells (fun i => amplify n (D i)) = fun i j => amplify n (cells D i j) := by
  funext i j
  simp only [cells,Short.repeat_scalar_mul,map_add]

theorem energy_repeat (hn : 0 < n) (M : Square s) :
    hsSquare (amplify n M) = hsSquare M := by
  change mass ((amplify n M)ᴴ * amplify n M) = mass (Mᴴ*M)
  rw [← amplify_star, ← amplify_mul, mass_repeat _ hn]

end BoundaryDomains.Bounds.Capacity
