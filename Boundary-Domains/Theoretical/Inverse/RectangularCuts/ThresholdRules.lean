import Theoretical.Inverse.RectangularCuts.CrossCorrection

/-! # One-sided contractions and scalar rescaling for arbitrary input and output orders -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

theorem column_left {L : Block ℂ k m} (A : Block ℂ m n) (hl : ‖L‖ ≤ 1) (ht : 0 ≤ t) :
    rectangularCount (L*A) t ≤ rectangularCount A t := by
  obtain ⟨R,hr,hk⟩ := column_cut A ht
  refine (column_bound (R:=L*R) ?_).trans ((rank_mul_le_right _ _).trans hk)
  rw [← Matrix.mul_sub]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans hr)

theorem column_right {B : Block ℂ n k} (A : Block ℂ m n) (hb : ‖B‖ ≤ 1) (ht : 0 ≤ t) :
    rectangularCount (A*B) t ≤ rectangularCount A t := by
  obtain ⟨R,hr,hk⟩ := column_cut A ht
  refine (column_bound (R:=R*B) ?_).trans ((rank_mul_le_left _ _).trans hk)
  rw [← Matrix.sub_mul]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hr)

theorem column_scale (A : Block ℂ m n) {c : ℂ} (hc : c ≠ 0) (ht : 0 ≤ t) :
    rectangularCount (c • A) (‖c‖*t) ≤ rectangularCount A t := by
  obtain ⟨R,hr,hk⟩ := column_cut A ht
  have hh : ‖c • A - c • R‖ ≤ ‖c‖*t := by
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have he := column_bound hh
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)] at he
  exact he.trans hk

end BoundaryDomains.Program
