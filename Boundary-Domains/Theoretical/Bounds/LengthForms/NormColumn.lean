import Statement.Bounds.GramTree.GramTreeData
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # A positive diagonal entry supplies a pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem positive_diagonal {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ}
    (h : M.PosSemidef) (hn : M ≠ 0) : ∃ i, 0 < M i i := by
  by_contra he
  apply hn
  ext i j
  have hd := eq_of_le_of_not_lt (h.diag_nonneg (i:=j)) (fun hl => he ⟨j,hl⟩)
  have hh : M *ᵥ Pi.single j 1 = 0 := by
    apply h.dotProduct_mulVec_zero_iff.mp
    simp [hd.symm]
  simpa [Matrix.mulVec_single_one] using congrFun hh i

theorem sample_line (h : IsProjection P) (hf : Entries F P) (hr : 0 < P.rank) :
    ∃ x : ℂ, 0 < x ∧ F.admits x ∧ ∃ U, Column F P U x := by
  have hn : P ≠ 0 := by
    rintro rfl
    simp at hr
  have hh := posSemidef_conjTranspose_mul_self P
  rw [h.hermitian,h.idem] at hh
  obtain ⟨i,hi⟩ := positive_diagonal hh hn
  let U : Block ℂ d 1 := P.submatrix id (fun _ => i)
  refine ⟨P i i,hi,hf i i,U,fun _ _ => hf _ _,?_,?_⟩
  · ext a b
    exact congrArg (fun M : Square d => M a i) h.idem
  ext a b
  have hl := congrArg (fun M : Square d => M i i) (show Pᴴ*P = P by rw [h.hermitian,h.idem])
  fin_cases a
  fin_cases b
  simpa [U,Matrix.mul_apply] using hl

end BoundaryDomains.Bounds.Bag
