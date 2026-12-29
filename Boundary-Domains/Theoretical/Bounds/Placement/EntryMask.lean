import Theoretical.Bounds.Placement.FieldMask
import Theoretical.Bounds.Box.StandardBox

/-! # Entries supported on a labelled coordinate axis -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem tag_row (e : I × Fin s ≃ Fin d) (a i : I) (x y : Fin s) (M : Square s) :
    (tag e a * M) (e (i,x)) y = if i = a then M x y else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i = a
  · subst i;simp [tag]
  · simp [tag,h]

theorem tag_entry (e : I × Fin s ≃ Fin d) (a i j : I) (x y : Fin s) (M : Square s) :
    (tag e a * M * (tag e a)ᴴ) (e (i,x)) (e (j,y)) = if i = a ∧ j = a then M x y else 0 := by
  rw [Matrix.mul_apply]
  simp only [tag_row,conjTranspose_apply]
  by_cases h : i = a <;> by_cases g : j = a <;> simp [h,g,tag]

end BoundaryDomains.Bounds.Capacity
