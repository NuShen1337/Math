import Theoretical.Bounds.CongruenceSeries.IdealSum

/-! # The column tests reduced modulo the numerator -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem mod_gram [Fintype V] {Z : Cells V b k s} (h : ∀ i j, ModZero p k (Z i j))
    (a l : Fin k) : ModZero p k (gram Z a l) := by
  exact mod_sum fun i => mod_sum fun j => (h i (j,a)).star.mul (h i (j,l))

theorem mod_columns [Fintype V] {Z : Cells V b k s} (h : ∀ i j, ModZero p k (Z i j)) :
    ModZero p k (∑ a, ∑ l, (residue Z a l)ᴴ * residue Z a l) := by
  have he : ModZero p k (∑ a, ∑ l, ((residue Z a l)ᴴ * residue Z a l -
      if a=l then (1 : Square s) else 0)) := by
    refine mod_sum fun a => mod_sum fun l => ?_
    have hG := mod_gram h a l
    by_cases hal : a=l
    · simp only [residue, hal, ↓reduceIte]
      exact (mod_gram h l l).square_minus
    · simp only [residue, hal, ↓reduceIte, sub_zero]
      exact hG.star.mul hG
  simp only [sum_sub_distrib] at he
  simpa only [sub_add_cancel] using he.add (mod_identity_sum p k)

end BoundaryDomains.Bounds.Capacity
