import Theoretical.Inverse.Discount.DiscountSum

/-! # Finite telescoping with an explicit accumulated charge -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable {u E : ℕ → ℝ}

theorem telescope (h : ∀ t, 1-u t+s^2*E (t+1) ≤ 2*E t + a*b^t*r) (n : ℕ) :
    ∑ t ∈ range n, weightAt s t * (1-u t) + ratio s ^ n * E n ≤
      E 0 + (∑ t ∈ range n, (ratio s*b)^t)*(a*r/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_le_mul_of_nonneg_left (h n) (weight_nonneg s n)
    rw [sum_range_succ,sum_range_succ,pow_succ,mul_pow]
    have hf : ratio s = s^2/2 := rfl
    unfold weightAt at he ih ⊢
    rw [show ratio s ^ n * ratio s = ratio s ^ n * (s^2/2) by rw [← hf]]
    linarith only [he,ih]

theorem limited_geometric (hx : 0 ≤ x) (hy : x ≤ 1/2) (n : ℕ) :
    ∑ t ∈ range n, x^t ≤ 2 := by
  have h₁ := (hasSum_geometric_of_lt_one hx (hy.trans_lt (by norm_num))).summable
  refine (h₁.sum_le_tsum _ fun i _ => pow_nonneg hx i).trans ?_
  rw [tsum_geometric_of_lt_one hx (hy.trans_lt (by norm_num)),inv_eq_one_div]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

end BoundaryDomains.Controller
