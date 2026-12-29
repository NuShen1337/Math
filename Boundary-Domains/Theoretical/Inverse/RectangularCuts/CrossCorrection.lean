import Theoretical.Inverse.RectangularCuts.CommonColumnNorm
import Theoretical.Foundations.Costs.OptimalCut

/-! # Transporting an operator-norm correction through its right support -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

theorem change_rows {A R : Block ℂ m n} {B : Block ℂ k n}
    (h : Aᴴ*A=Bᴴ*B) (hr : ‖A-R‖ ≤ t) :
    ∃ S : Block ℂ k n, ‖B-S‖ ≤ t ∧ S.rank ≤ R.rank := by
  obtain ⟨P,hp,he,hrk⟩ := right_subspace R
  refine ⟨B*P,?_,(rank_mul_le_right _ _).trans hrk.le⟩
  have hf : B-B*P=B*(1-P) := by rw [Matrix.mul_sub,Matrix.mul_one]
  have hg : A*(1-P)=(A-R)*(1-P) := by
    rw [Matrix.sub_mul,Matrix.mul_sub R,Matrix.mul_one,he,sub_self,sub_zero]
  rw [hf,← same_gram_norm h,hg]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Residual.complement hp).norm_le_one).trans hr)

theorem column_bound {A R : Block ℂ m n} (hr : ‖A-R‖ ≤ t) :
    rectangularCount A t ≤ R.rank := by
  obtain ⟨H,hh⟩ := column_model A
  obtain ⟨S,hs,hk⟩ := change_rows hh.symm hr
  rw [same_gram_count hh.symm]
  exact (badCount_le_rank hs).trans hk

theorem column_cut (A : Block ℂ m n) (ht : 0 ≤ t) :
    ∃ R : Block ℂ m n, ‖A-R‖ ≤ t ∧ R.rank ≤ rectangularCount A t := by
  obtain ⟨H,hh⟩ := column_model A
  obtain ⟨S,hs,hk⟩ := spectral_cut H ht
  obtain ⟨R,hr,he⟩ := change_rows hh hs
  rw [same_gram_count hh.symm]
  exact ⟨R,hr,he.trans hk⟩

end BoundaryDomains.Program
