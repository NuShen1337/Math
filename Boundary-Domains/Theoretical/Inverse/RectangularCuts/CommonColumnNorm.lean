import Statement.Inverse.RectangularCuts.ColumnCount
import Theoretical.Foundations.HermitianForms.RelativeTrace
import Theoretical.Foundations.HermitianForms.DiagonalMetric
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Matrices with a common Gramian have identical norms on all column subspaces -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

theorem column_model (A : Block ℂ m n) :
    ∃ H : Square n, Hᴴ*H = Aᴴ*A := by
  have h := posSemidef_conjTranspose_mul_self A
  let U := h.1.eigenvectorUnitary
  let a := h.1.eigenvalues
  have he : Aᴴ*A = resolve U a := h.1.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := h.eigenvalues_nonneg
  refine ⟨resolve U (fun i => Real.sqrt (a i)),?_⟩
  rw [resolve_star,resolve_mul,he]
  simp only [Real.mul_self_sqrt (ha _)]

theorem same_gram_count {A : Block ℂ m n} {B : Block ℂ k n}
    (h : Aᴴ*A=Bᴴ*B) (t : ℝ) : rectangularCount A t = rectangularCount B t := by
  unfold rectangularCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have he (X Y : Square n) (hx : X.IsHermitian) (hy : Y.IsHermitian) (ht : X=Y) :
      hx.eigenvalues=hy.eigenvalues := by subst Y; rfl
  rw [he _ _ (isHermitian_conjTranspose_mul_self A) (isHermitian_conjTranspose_mul_self B) h]

theorem same_gram_norm {A : Block ℂ m n} {B : Block ℂ k n}
    (h : Aᴴ*A=Bᴴ*B) (P : Square n) : ‖A*P‖=‖B*P‖ := by
  have he : (A*P)ᴴ*(A*P)=(B*P)ᴴ*(B*P) := by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ,h,Matrix.mul_assoc Bᴴ,Matrix.mul_assoc]
  have hu := congrArg Norm.norm he
  rw [l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self] at hu
  nlinarith [norm_nonneg (A*P),norm_nonneg (B*P)]

theorem right_subspace (A : Block ℂ m n) :
    ∃ P : Square n, IsProjection P ∧ A*P=A ∧ P.rank=A.rank := by
  obtain ⟨P,_,hp,_,_,ha,_,hr⟩ := Factor.range_matrix (F:=.complex) (A:=Aᴴ)
    (by simp [Coeff.admits])
  refine ⟨P,hp,?_,by rwa [rank_conjTranspose] at hr⟩
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian]
    using congrArg conjTranspose ha

end BoundaryDomains.Program
