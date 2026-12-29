import Statement.Bounds.Letters.OutputTiles

/-! # Combining signs in the adjoint product -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem signed_product (x y : Bool) (A B : Square s) :
    Reader.flip (x ^^ y) (Aᴴ * B) = (Reader.flip x A)ᴴ * Reader.flip y B := by
  cases x <;> cases y <;> simp [Reader.flip]

theorem square_sum [Fintype I] (A : I → Square s) :
    (∑ i, ∑ j, (A i)ᴴ * A j) = (∑ i, A i)ᴴ * (∑ j, A j) := by
  rw [conjTranspose_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (Matrix.mul_sum _ _ _).symm

theorem signed_bill [Fintype V] (G : V → V → Prop) (D : Table (Letter V b k) s) (n : ℕ) :
    (∑ p : Output G b k n, Reader.flip (mark p) ((tileVal D (leg₁ p))ᴴ * tileVal D (leg₂ p))) =
      ∑ e : TestKey G b k, (∑ i, piece D e i)ᴴ * (∑ i, piece D e i) := by
  rw [Fintype.sum_sum_type]
  have he : (∑ p : Fin (n+1) × Bool,
      Reader.flip (mark (G := G) (b := b) (k := k) (n := n) (.inr p))
        ((tileVal D (leg₁ (G := G) (n := n) (.inr p)))ᴴ *
          tileVal D (leg₂ (G := G) (n := n) (.inr p)))) = 0 := by
    simp [Fintype.sum_prod_type,mark,leg₁,leg₂,tileVal,Reader.flip]
  rw [he,add_zero,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type,← square_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    signed_product (negativeTag e i) (negativeTag e j) _ _

end BoundaryDomains.Bounds.Capacity
