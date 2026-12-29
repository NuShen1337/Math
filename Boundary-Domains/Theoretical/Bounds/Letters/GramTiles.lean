import Theoretical.Bounds.Letters.InputAverage

/-! # Identity terms occur only on diagonal Gram blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem constant_part (D : Table (Letter V b k) s) (h l : Fin k) :
    (∑ x : Bool, ∑ y : Bool, piece (G := G) D (.inl (h,l)) (none,x,y)) =
      -( (4 : ℂ) • (if h = l then 1 else 0 : Square s)) := by
  by_cases he : h = l
  · subst l
    simp only [piece,negativeTag,ite_true,Reader.flip,factor,tileVal,Fintype.sum_bool]
    rw [show (4 : ℂ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    abel
  · rw [ite_eq_right he,smul_zero,neg_zero]
    simpa only [piece,negativeTag,ite_eq_right he,factor,tileVal] using cancel_pair (1 : Square s)

theorem gram_tiles [Fintype V] (G : V → V → Prop) (D : Table (Letter V b k) s) (h l : Fin k) :
    (∑ p : Tag V b, piece (G := G) D (.inl (h,l)) p) =
      (4 : ℂ) • residue (cells D) h l := by
  have ha (p : V × Fin b) :
      (∑ x : Bool, ∑ y : Bool, piece (G := G) D (.inl (h,l)) (some p,x,y)) =
        (4 : ℂ) • ((cells D p.1 (p.2,h))ᴴ * cells D p.1 (p.2,l)) :=
    four_products (fun x => D (p.1,(p.2,h),x)) (fun y => D (p.1,(p.2,l),y))
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_prod_type,constant_part,residue,gram,smul_sub,Finset.smul_sum]
  rw [sub_eq_add_neg,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => ha (i,j)

end BoundaryDomains.Bounds.Capacity
