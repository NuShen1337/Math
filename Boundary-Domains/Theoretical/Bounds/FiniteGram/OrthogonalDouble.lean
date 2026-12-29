import Statement.Bounds.Spectra.SpectralData

/-! # Doubling the scalar Gram identity over a conjugation-closed coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem orthogonal_double (b : ℂ) (h : Aᴴ*A = (w:ℂ) • (1 : Square n))
    (h' : A*Aᴴ = (w:ℂ) • (1 : Square n)) :
    let T := fromBlocks A ((-b) • (1 : Square n)) (star b • (1 : Square n)) Aᴴ
    Tᴴ*T = (((w+‖b‖^2:ℝ):ℂ)) • 1 ∧ T*Tᴴ = (((w+‖b‖^2:ℝ):ℂ)) • 1 := by
  have hb : b * star b = ((‖b‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hc : star b * b = ((‖b‖^2:ℝ):ℂ) := (mul_comm _ _).trans hb
  simp only [fromBlocks_conjTranspose,conjTranspose_conjTranspose,conjTranspose_smul,
    conjTranspose_one,star_neg,star_star,fromBlocks_multiply,h,h',Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,neg_mul_neg,hb,hc,Complex.ofReal_add]
  simp only [neg_smul,neg_add_cancel,add_neg_cancel,← add_smul]
  rw [← fromBlocks_one (l:=Fin n) (m:=Fin n) (α:=ℂ),fromBlocks_smul]
  simp [add_comm]

end BoundaryDomains.Bounds.Spectral
