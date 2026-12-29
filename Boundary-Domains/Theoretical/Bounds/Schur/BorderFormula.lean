import Statement.Bounds.Schur.BorderData

/-! # Bordering any nonsingular principal pivot block -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {H : Matrix V V ℂ} {xs : List V}

theorem border_factor {J : Type} [Fintype J] [DecidableEq J]
    (hh : (principal H xs).det ≠ 0) (f g : J → V) :
    (H.submatrix (Sum.elim xs.get f) (Sum.elim xs.get g)).det =
      (principal H xs).det * ((residual H xs).submatrix f g).det := by
  let B := H.submatrix xs.get g
  let C := H.submatrix f xs.get
  let L := H.submatrix f g
  let A := principal H xs
  let : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hh)
  have he : H.submatrix (Sum.elim xs.get f) (Sum.elim xs.get g) =
      Matrix.fromBlocks A B C L := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  have hr : L-C*A⁻¹*B = (residual H xs).submatrix f g := by
    apply Matrix.ext
    intro i j
    rfl
  rw [he,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,hr]

theorem list_border (xs : List V) (i : V) :
    (i::xs).get ∘ prepend xs.length = Sum.elim xs.get (fun _ => i) := by
  funext x
  rcases x with a|a
  · rfl
  · rfl

theorem border_one (hh : (principal H xs).det ≠ 0) (i j : V) :
    (bordered H xs i j).det = (principal H xs).det * residual H xs i j := by
  rw [bordered,← Matrix.det_submatrix_equiv_self (prepend xs.length),
    Matrix.submatrix_submatrix,list_border,list_border,border_factor hh,Matrix.det_fin_one]
  rfl

end BoundaryDomains.Bounds.Schur
