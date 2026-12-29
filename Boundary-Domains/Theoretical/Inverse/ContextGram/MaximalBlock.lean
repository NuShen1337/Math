import Theoretical.Foundations.Reader.CliqueRank
import Theoretical.Inverse.Moving.ProjectionMinimum
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # An eigenprojection has a nonzero block of maximal norm -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {I : Type} [Fintype I] {d m b : ℕ} {F : Coeff} {z : ℝ}

theorem maximal_piece {P : Table I m} {R : Square m}
    (hs : ∑ i, P i = 1) (hr : ‖R‖ = 1) :
    ∃ i, 0 < ‖P i * R‖ ∧ ∀ j, ‖P j * R‖ ≤ ‖P i * R‖ := by
  have h : ∃ j, 0 < ‖P j * R‖ := by
    by_contra! hn
    have he : (∑ j, P j)*R = 0 := by
      rw [Matrix.sum_mul]
      exact sum_eq_zero fun j _ => norm_le_zero_iff.mp (hn j)
    rw [hs,Matrix.one_mul] at he
    rw [he,norm_zero] at hr
    norm_num at hr
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖P i * R‖) ⟨j,mem_univ _⟩
  exact ⟨i,hj.trans_le (hi _ (mem_univ _)),fun k => hi k (mem_univ _)⟩

theorem eigenvalue_bound {P : Table I m} (hc : Clique P) (hs : ∑ i, P i = 1)
    {A R : Square m} {a : ℝ} (hr : ‖R‖ = 1) (ha : A*R = a • R)
    (hz : 0 ≤ z) (he : ∀ i, P i*A*P i=0) (ht : ∀ i j, i≠j → ‖P i*A*P j‖ ≤ z) :
    |a| ≤ (Fintype.card I - 1 : ℕ) * z := by
  obtain ⟨i,hi,hh⟩ := maximal_piece hs hr
  have hm : ∑ j ∈ univ.erase i, P i*A*P j*R = a • (P i*R) := by
    have hn : (∑ j, P i*A*P j*R) = a • (P i*R) := by
      rw [← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_one,Matrix.mul_assoc,ha,Matrix.mul_smul]
    rwa [← sum_erase_add _ _ (mem_univ i),he,Matrix.zero_mul,add_zero] at hn
  apply le_of_mul_le_mul_right _ hi
  rw [← Real.norm_eq_abs,← norm_smul,← hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ univ.erase i, z*‖P i*R‖ := by
      apply sum_le_sum
      intro j hj
      have hx : P i*A*P j*R=P i*A*P j*(P j*R) := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc (P i*A) (P j) (P j), (hc.proj j).idem]
      rw [hx]
      exact (norm_mul_le _ _).trans (mul_le_mul (ht i j (mem_erase.mp hj).1.symm)
        (hh j) (norm_nonneg _) hz)
    _ = _ := by
      rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,mul_assoc]

end BoundaryDomains.Binary
