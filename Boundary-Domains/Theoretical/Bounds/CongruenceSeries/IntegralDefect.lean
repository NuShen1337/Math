import Theoretical.Bounds.CongruenceSeries.GramResidue

/-! # Entrywise division of the sum of squares -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem mod_cross {Z : Cells V b k s} (h : ∀ i j, ModZero p k (Z i j))
    (e : Edge G) (i j : Slot b k) : ModZero p k (cross Z e i j) := by
  exact (h e.val.1 i).star.mul (h e.val.2 j)

theorem local_defect [Fintype V] (G : V → V → Prop) {Z : Cells V b k s} (hk : 0 < k)
    (h : ∀ i j, ModZero p k (Z i j)) : localized p (shrink k (defect G Z)) := by
  refine ModZero.divide ((mod_columns h).add (mod_sum fun e => mod_sum fun i =>
    mod_sum fun j => ?_)) hk
  exact (mod_cross h e i j).star.mul (mod_cross h e i j)

end BoundaryDomains.Bounds.Capacity
