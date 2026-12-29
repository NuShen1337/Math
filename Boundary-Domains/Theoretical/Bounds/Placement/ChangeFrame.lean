import Theoretical.Bounds.Calibration.CalibrationWrite

/-! # Rotating a whole frame moves both columns by the same unitary -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem change_frame [Fintype I] {Z : I → Block ℂ d s} (h : Box F Z)
    (U : unitary (Square d)) (hf : Entries F U.val) :
    Box F (fun i => U.val * Z i) := by
  refine ⟨fun i => hf.mul (h.field i),?_,h.order⟩
  intro i j
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (Z i)ᴴ,
    show U.valᴴ*U.val=1 from U.property.1,Matrix.mul_one,h.gram]

theorem change_column [Fintype I] (Z : I → Block ℂ d s) (f : Table I s) (U : Square d) :
    pack (fun i => U * Z i) f = U * pack Z f := by
  simp only [pack,Matrix.mul_sum,Matrix.mul_assoc]

theorem written_entries [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s}
    {X : Table L s} (hz : Box F Z) (hx : Action F S X) :
    Entries F (leftCol S Z X) ∧ Entries F (rightCol S Z X) := by
  have hf : ∀ a l, Entries F (uniform (Option J) X a l) := fun _ => hx.field
  exact ⟨hz.stack_entries (shape_field hf _),hz.stack_entries (shape_field hf _)⟩

end BoundaryDomains.Bounds.Capacity
