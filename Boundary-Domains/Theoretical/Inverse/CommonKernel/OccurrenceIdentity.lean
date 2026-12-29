import Statement.Inverse.CommonKernel.JointPrefix
import Theoretical.Inverse.Shortening.ClearTerms

/-! # Clearing denominators and repeating signed words preserves a simultaneous kernel -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem signed_copies (a : ℤ) (A : Square d) :
    (∑ _ : Fin a.natAbs, Free.signed (decide (a<0)) A) = (a:ℂ) • A := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  by_cases h : a < 0
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h,Int.cast_neg,neg_smul]
    simp [Free.signed,h]
  · rw [← Int.cast_natCast,Int.natAbs_of_nonneg (le_of_not_gt h)]
    simp [Free.signed,h]

theorem read_sum (X : Table V d) (f : Expr V) :
    readSum X f = (Short.denom (Short.terms f):ℂ) • eval X f := by
  rw [readSum,Fintype.sum_sigma,← Short.terms_value X f,Short.original,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : Fin (Short.integer (Short.terms f) i).natAbs,
    Free.signed (decide (Short.integer (Short.terms f) i < 0))
      (Short.wordValue X (Short.terms f i).2)) = _
  rw [signed_copies,Short.cleared_coefficient,mul_smul]

theorem read_kernel (X : Table V d) (f : Expr V) (K : Block ℂ d D) :
    readSum X f * K = 0 ↔ eval X f * K = 0 := by
  have h := Short.denom_pos (Short.terms f)
  have hn : (Short.denom (Short.terms f):ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [read_sum,Matrix.smul_mul,smul_eq_zero]
  exact or_iff_right hn

end BoundaryDomains.Common
