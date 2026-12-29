import Statement.Inverse.DiscountCode.ApproxData
import Theoretical.Inverse.DiscountCode.TermBound
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A common denominator clears the entire prefix -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.common_next (W : Weights) (i : ℕ) :
    W.common (i+1)=W.common i * W.denom i := by
  exact prod_range_succ _ i

theorem Weights.common_pos (W : Weights) (i : ℕ) : 0 < W.common i := by
  exact prod_pos (fun j _ => W.denom_pos j)

theorem Weights.combined_gt (W : Weights) (q : ℚ) (i : ℕ) : 1 < W.combined q i := by
  rw [combined,common_next]
  have hh : 1* (1*2) ≤ q.den*(W.common i*W.denom i) :=
    Nat.mul_le_mul q.den_pos (Nat.mul_le_mul (W.common_pos i) (W.denom_floor i))
  exact hh

theorem scaled_term (W : Weights) (B : ℕ → Prop) (i : ℕ) :
    ∃ a : ℤ, (W.term B i:ℝ)*(W.denom i:ℝ)=a := by
  by_cases hi : B i
  · have hm : (W.denom i:ℝ) ≠ 0 := by exact_mod_cast (W.denom_pos i).ne'
    exact ⟨1,by rw [term_yes W hi,W.weight_cast,div_mul_cancel₀ _ hm,Int.cast_one]⟩
  exact ⟨0,by rw [term_no W hi,Rat.cast_zero,zero_mul,Int.cast_zero]⟩

theorem scaled_prefix (W : Weights) (B : ℕ → Prop) (i : ℕ) :
    ∃ a : ℤ, (W.prefixSum B i:ℝ)*(W.common i:ℝ)=a := by
  induction i with
  | zero => exact ⟨0,by simp [Weights.prefixSum]⟩
  | succ i ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := scaled_term W B i
    refine ⟨a*W.denom i+b*W.common i,?_⟩
    rw [prefix_add,Weights.common_next]
    push_cast
    rw [← ha,← hb]
    ring

end BoundaryDomains.Discount
