import Theoretical.Foundations.Coefficients.EntryAlgebra
import Statement.Foundations.Reader.ReaderData

/-! # The projection of a balanced three-axis test has length squared one third -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {F : Coeff} {K A B D E U : Square d} {R : Question d}
variable {Z : Answer → Block ℂ d m}

variable {ι : Type} [Fintype ι] {T : Table ι d} {W P : Square d}

theorem three_axes (h : ∑ i, T i = 1) (hw : IsProjection W) (s : Finset ι) (hn : s.card = 3)
    (he : ∀ i ∈ s, W * T i * W = W * P * W) (hz : ∀ i ∉ s, T i * W = 0) :
    (3:ℂ) • (W*P*W) = W := by
  have ht : ∑ i ∈ s, W*T i*W = ∑ i, W*T i*W := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Matrix.mul_assoc,hz _ hi,Matrix.mul_zero]
  rw [Finset.sum_congr rfl he,Finset.sum_const,hn,← Matrix.sum_mul,← Matrix.mul_sum,h,
    Matrix.mul_one,hw.idem] at ht
  rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
  exact ht

omit [Fintype ι] in
theorem triple_map (hp : IsProjection P) (hw : IsProjection W)
    (he : (3:ℂ) • (W*P*W) = W) (hf : Entries F P) (hg : Entries F W) :
    ∃ L : Square d, Entries F L ∧ P*L=L ∧ Lᴴ*L = (3:ℂ) • W := by
  refine ⟨(3:ℂ) • (P*W),(hf.mul hg).smul (by simpa using F.rational_scalar 3),?_,?_⟩
  · rw [Matrix.mul_smul,← Matrix.mul_assoc,hp.idem]
  · rw [conjTranspose_smul,conjTranspose_mul,hw.hermitian,hp.hermitian,
      Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_assoc W P P,hp.idem,he]
    simp

end BoundaryDomains.Reader
