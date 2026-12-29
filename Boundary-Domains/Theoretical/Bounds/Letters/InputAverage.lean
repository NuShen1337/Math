import Statement.Bounds.Letters.EnergyTiles

/-! # Expanding a product of two arithmetic means -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem four_products (X Y : Bool → Square s) :
    (∑ a, ∑ c, (X a)ᴴ * Y c) =
    (4 : ℂ) • (((2 : ℂ)⁻¹ • (X false + X true))ᴴ * ((2 : ℂ)⁻¹ • (Y false + Y true))) := by
  simp only [Fintype.sum_bool,conjTranspose_smul,star_inv₀,star_ofNat,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,show (4 : ℂ) * (2⁻¹*2⁻¹) = 1 by norm_num,one_smul]
  rw [conjTranspose_add,add_mul,mul_add,mul_add]
  abel

theorem cancel_pair (X : Square s) : (∑ a : Bool, ∑ _ : Bool, Reader.flip a X) = 0 := by
  simp only [Fintype.sum_bool,Reader.flip,ite_true,Bool.false_eq_true,ite_false]
  abel

end BoundaryDomains.Bounds.Capacity
