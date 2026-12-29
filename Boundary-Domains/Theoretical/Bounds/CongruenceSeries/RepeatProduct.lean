import Theoretical.Bounds.EdgeCapacity.RepeatedValue
import Statement.Bounds.CongruenceSeries.IntegralData

/-! # Repetition commutes with the two families of tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem gram_repeat [Fintype V] (n : ℕ) (Z : Cells V b k s) (a l : Fin k) :
    gram (fun i j => amplify n (Z i j)) a l = amplify n (gram Z a l) := by
  simp only [gram,map_sum,amplify_mul,amplify_star]

theorem cross_repeat (n : ℕ) (Z : Cells V b k s) (e : Edge G) (i j : Slot b k) :
    cross (fun v a => amplify n (Z v a)) e i j = amplify n (cross Z e i j) := by
  rw [cross,cross,amplify_mul,amplify_star]

theorem residue_repeat [Fintype V] (n : ℕ) (Z : Cells V b k s) (a l : Fin k) :
    residue (fun i j => amplify n (Z i j)) a l = amplify n (residue Z a l) := by
  rw [residue,residue,gram_repeat,map_sub]
  split
  · rw [← Factor.repeat_eq n (1 : Square s),Factor.repeat_one]
  · rw [map_zero]

end BoundaryDomains.Bounds.Capacity
