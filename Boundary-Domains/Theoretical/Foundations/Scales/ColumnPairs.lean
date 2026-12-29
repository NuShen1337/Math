import Statement.Foundations.Scales.ScaleData
import Theoretical.Foundations.Coefficients.Alignment

/-! # Projection to complementary coordinate blocks of a scaled isometry -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem split_gram (Y : Block ℂ (m+n) d) (Z : Block ℂ (m+n) k) :
    Yᴴ*Z = (highRows Y)ᴴ*highRows Z + (lowRows Y)ᴴ*lowRows Z := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.add_apply,conjTranspose_apply,highRows,lowRows,
    submatrix_apply,id_eq]
  exact Fin.sum_univ_add _

theorem high_pad (n : ℕ) (Y : Block ℂ m k) : highRows (padRows n Y) = Y := by
  ext i j
  simp [highRows,padRows]

theorem low_pad (n : ℕ) (Y : Block ℂ m k) : lowRows (padRows n Y) = 0 := by
  ext i j
  simp [lowRows,padRows]

theorem fields_pad (n : ℕ) {Y : Block ℂ m k} (hy : ∀ i j, F.admits (Y i j)) :
    ∀ i j, F.admits (padRows n Y i j) := by
  intro i j
  cases i using Fin.addCases
  · simpa [padRows] using hy _ j
  · simpa [padRows] using F.zero

theorem column_gram {T : Square d} (h : Tᴴ*T = (c:ℂ) • (1 : Square d))
    (e : Fin k → Fin d) (he : Function.Injective e) :
    (T.submatrix id e)ᴴ * T.submatrix id e = (c:ℂ) • (1 : Square k) := by
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,h]
  ext i j
  simp [one_apply,he.eq_iff]

theorem column_cross {T : Square (m+n)} (h : Tᴴ*T = (c:ℂ) • (1 : Square (m+n))) :
    (T.submatrix id (Fin.castAdd n))ᴴ * T.submatrix id (Fin.natAdd m) = 0 := by
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,h]
  ext i j
  have hn : Fin.castAdd n i ≠ Fin.natAdd m j := fun e => by
    have he := congrArg Fin.val e
    simp only [Fin.val_castAdd,Fin.val_natAdd] at he
    omega
  simp [one_apply,hn]

end BoundaryDomains.Factor
