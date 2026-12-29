import Statement.Bounds.LayerPrice.SliceData
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! # Natural rescaling is equivariant even on singular Gram matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem conjugate_root (A : Square m) (ha : 0 ≤ A)
    (D : Square m) (hd : D*Dᴴ = 1) :
    CFC.sqrt (Dᴴ*A*D) = Dᴴ*CFC.sqrt A*D := by
  apply CFC.sqrt_unique (b := Dᴴ * CFC.sqrt A * D) _
    (star_left_conjugate_nonneg (CFC.sqrt_nonneg A) D)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D Dᴴ,hd,Matrix.one_mul,← Matrix.mul_assoc (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self A ha]

theorem natural_rotation (U : Block ℂ d n) (A : Block ℂ d m) (D : Square m)
    (hr : R*Rᴴ = 1) (hd : D*Dᴴ = 1) (hd' : Dᴴ*D = 1) :
    natural (U*R) (A*D) = natural U A * D := by
  have he : ((U*R)ᴴ*(A*D))ᴴ*((U*R)ᴴ*(A*D)) = Dᴴ*((Uᴴ*A)ᴴ*(Uᴴ*A))*D := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᴴ,hr,Matrix.one_mul]
  have hg : 0 ≤ (Uᴴ*A)ᴴ*(Uᴴ*A) := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_conjTranspose_mul_self _)
  unfold natural scale
  rw [he,conjugate_root _ hg D hd,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    inv_eq_left_inv hd,inv_eq_left_inv hd']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D Dᴴ,hd,Matrix.one_mul]

end BoundaryDomains.Bounds.Budget
