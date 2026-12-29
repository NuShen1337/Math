import Statement.Inverse.MixedMoments.MomentTest
import Theoretical.Inverse.Division.DivisionEval

/-! # The rational expression evaluates to the required matrix residual -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Program Finset

variable {ι : Type*} {d : ℕ}

theorem shift_sum {R : Type*} [Ring R] [StarRing R] (H W : R) (n : ℕ) :
    W * (∑ j ∈ range n, W^j * H * (star W)^j) * star W + H =
      ∑ j ∈ range (n+1), W^j * H * (star W)^j := by
  rw [sum_range_succ',Finset.mul_sum,Finset.sum_mul]
  simp only [pow_zero,one_mul,mul_one,pow_succ' W,pow_succ (star W),mul_assoc]

theorem eval_sum (X : Table (ι ⊕ Bool) d) (h : Expr ι) (N : ℕ) :
    eval X (orbitSum h N) =
      ∑ j ∈ range N, X (.inr false)^j * eval (X ∘ Sum.inl) h * (star (X (.inr false)))^j := by
  induction N with
  | zero => simp [orbitSum,eval]
  | succ n ih =>
    simp only [orbitSum,eval,ih,eval_rename,writer]
    exact shift_sum _ _ n

theorem eval_test (X : Table (ι ⊕ Bool) d) (h : Expr ι) (N : ℕ) (t ε : ℚ) :
    eval X (test N t ε h) =
      residual N t ε (eval (X ∘ Sum.inl) h) (X (.inr false)) (X (.inr true)) := by
  simp only [test,eval,writer,eval_sum,residual,orbit,Rat.cast_inv,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,smul_mul_assoc,one_mul,neg_smul,neg_mul,
    sub_eq_add_neg,star_eq_conjTranspose]

end BoundaryDomains.Moment
