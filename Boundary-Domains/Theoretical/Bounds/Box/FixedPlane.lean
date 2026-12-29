import Theoretical.Bounds.Box.FlatPlane
import Theoretical.Bounds.Box.RowSurjection

/-! # A full test supported on a column is its entire range -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem flat_eq (hp : IsProjection P) (hr : P.rank = s)
    {Y : Block ℂ s d} (he : P = A*Y)
    (hn : 0 < n) (ha : Aᴴ*A = (n : ℂ) • (1 : Square s)) : P = flat n A := by
  have he' : flat n A * P = P := by rw [he,← Matrix.mul_assoc,flat_left hn ha]
  have hf : P * flat n A = flat n A := by
    rw [flat,Matrix.mul_smul,← Matrix.mul_assoc,column_fixed hp hr he]
  have ht := congrArg Matrix.conjTranspose he'
  rw [conjTranspose_mul,hp.hermitian,(flat_proj hn ha).hermitian,hf] at ht
  exact ht.symm

theorem flat_annihilate (hn : 0 < n) (ha : Aᴴ*A = (n : ℂ) • (1 : Square s)) :
    Q * flat n A = 0 ↔ Q*A = 0 := by
  constructor
  · intro h
    calc
      _ = Q*(flat n A*A) := by rw [flat_left hn ha]
      _ = 0 := by rw [← Matrix.mul_assoc,h,Matrix.zero_mul]
  · intro h
    rw [flat,Matrix.mul_smul,← Matrix.mul_assoc,h,Matrix.zero_mul,smul_zero]

end BoundaryDomains.Bounds.Panels
