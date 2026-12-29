import Statement.Inverse.ImaginaryTrace.SignBudget
import Theoretical.Inverse.BlockRanks.FiniteRows
import Theoretical.Foundations.Corners.CornerLift

/-! # The range of J plus i gives a sign projection with an exact rank error -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem rank_minus (A : Block ℂ d m) : (-A).rank = A.rank := by
  rw [← neg_one_smul ℂ A,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-1:ℂ) ≠ 0))]

theorem rank_difference (A B : Block ℂ d m) : (A-B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg,← rank_minus B]
  exact rows_add _ _

theorem sign_range (hJ : J ∈ unitary (Square d)) :
    ∃ P : Square d, IsProjection P ∧ (J - (-Complex.I) • (1 : Square d)) * (1-P) = 0 ∧
      J * P - Complex.I • P = (J + Complex.I • (1 : Square d)) -
        (Complex.I+Complex.I) • P ∧ (J*P - Complex.I • P).rank ≤ (J*J+1).rank := by
  let A := J + Complex.I • (1 : Square d)
  obtain ⟨P,hp,hr⟩ := projection_onto A.mulVecLin.range
  obtain ⟨B,hB⟩ := range_factor hr.le
  have h₁ : P*A = A := hp.mul_eq_of_range hr.ge
  have h₂ : Aᴴ*P = Aᴴ := by
    simpa only [conjTranspose_mul,hp.hermitian] using congrArg Matrix.conjTranspose h₁
  have h₃ : Complex.I • (J*Aᴴ) = A := by
    have hu : J * Jᴴ = 1 := hJ.2
    unfold A
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_one,Complex.star_def,
      Complex.conj_I,Matrix.mul_add,hu,Matrix.mul_smul,Matrix.mul_one,smul_add,
      smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,add_comm]
  have h₄ : A*P = A := by
    rw [← h₃,Matrix.smul_mul,Matrix.mul_assoc,h₂]
  have h₅ : (J - Complex.I • (1 : Square d)) * A = J*J+1 := by
    unfold A
    rw [Matrix.sub_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
    abel
  refine ⟨P,hp,?_,?_,?_⟩
  · rw [neg_smul,sub_neg_eq_add,Matrix.mul_sub,Matrix.mul_one,h₄,sub_self]
  · change J*P - Complex.I • P = A - _
    have h₆ : A = J*P + Complex.I • P := by
      simpa only [A,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] using h₄.symm
    rw [h₆,add_smul]
    abel
  · have hz : J*P - Complex.I • P = (J*J+1)*B := by
      rw [← h₅,Matrix.mul_assoc,hB,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
    rw [hz]
    exact rank_mul_le_left _ _

theorem sign_commutator
    (he : J*P - Complex.I • P = (J + Complex.I • (1 : Square d)) -
      (Complex.I+Complex.I) • P)
    (hr : (J*P - Complex.I • P).rank ≤ (J*J+1).rank) (X : Square d) :
    (P*X-X*P).rank ≤ (J*X-X*J).rank + 2*(J*J+1).rank := by
  let E := J*P - Complex.I • P
  have ht : (Complex.I + Complex.I) • (P*X-X*P) =
      (J*X-X*J) - E*X + X*E := by
    unfold E
    rw [he,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,smul_sub]
    abel
  have h₁ := rows_add ((J*X-X*J) - E*X) (X*E)
  rw [← ht,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero))] at h₁
  have h₂ := rank_difference (J*X-X*J) (E*X)
  have h₃ := (rank_mul_le_left E X).trans hr
  have h₄ := (rank_mul_le_right X E).trans hr
  omega

end BoundaryDomains.Moment
