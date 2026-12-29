import Theoretical.Inverse.ContextGram.RowOperator

/-! # The entire column Gram matrix of one context -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {I : Type} [Fintype I] {d m b : ℕ} {F : Coeff} {z : ℝ}

theorem answer_gram {M : Table I d} {P : Table I m} {W : Block ℂ d m}
    (h : Fits F (fun i j => i ≠ j) z M) (hz : 0 ≤ z)
    (hc : Clique P) (hs : ∑ i, P i = 1)
    (hi : ∀ i, (W*P i)ᴴ*(W*P i)=P i) (hm : ∀ i, M i*(W*P i)=W*P i) :
    ‖Wᴴ*W-1‖ ≤ (Fintype.card I-1 : ℕ) * z := by
  have hv (i j) : P i * (Wᴴ*W-1) * P j = (W*P i)ᴴ*(W*P j)-P i*P j := by
    rw [conjTranspose_mul,(hc.proj i).hermitian,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  refine block_bound hc hs ((isHermitian_conjTranspose_mul_self W).sub isHermitian_one) hz
    (fun i => ?_) (fun i j he => ?_)
  · rw [hv,hi,(hc.proj i).idem,sub_self]
  rw [hv,hc.orth _ _ he,sub_zero]
  have hn (r) : ‖W*P r‖ ≤ 1 := by
    have hk := l2_opNorm_conjTranspose_mul_self (W*P r)
    rw [hi] at hk
    nlinarith [(hc.proj r).norm_le_one]
  have hr : ‖(W*P i)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hn _
  have hu : (W*P i)ᴴ*(W*P j)=(W*P i)ᴴ*(M i*M j)*(W*P j) := by
    have ht := congrArg conjTranspose (hm i)
    rw [conjTranspose_mul,(h.proj i).hermitian] at ht
    rw [← Matrix.mul_assoc (W*P i)ᴴ (M i) (M j),ht,Matrix.mul_assoc,hm]
  rw [hu]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans
    ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (h.edge i j he))))

end BoundaryDomains.Binary
