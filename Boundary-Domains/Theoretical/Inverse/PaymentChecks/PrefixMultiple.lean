import Statement.Inverse.PaymentChecks.LeastPower
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Theoretical.Inverse.AlgebraicPrice.PartialFraction

/-! # Each term divides the shorter prefix denominator -/

noncomputable section
namespace BoundaryDomains.Discount

open Finset
open scoped Classical

variable {W : Weights} {B : ℕ → Prop} {x : ℝ}

theorem Weights.term_divides (W : Weights) {j i : ℕ} (h : j ≤ i) :
    W.denom j ∣ W.cutDenom i := by
  exact mul_dvd_mul (mul_dvd_mul_left 2 (pow_dvd_pow _ (W.increasing.monotone h)))
    (dvd_prod_of_mem W.slots (mem_range.mpr (Nat.lt_succ_of_le h)))

theorem shorter_prefix (W : Weights) (B : ℕ → Prop) (i : ℕ) :
    ∃ a : ℤ, (W.prefixSum B (i+1):ℝ) * (W.cutDenom i:ℝ) = a := by
  have ht (j : ℕ) (_ : j ∈ range (i+1)) :
      ∃ a : ℤ, (W.term B j:ℝ) * (W.cutDenom i:ℝ) = a := by
    rename_i hj
    obtain ⟨a,ha⟩ := scaled_term W B j
    obtain ⟨b,hb⟩ := W.term_divides (Nat.le_of_lt_succ (mem_range.mp hj))
    refine ⟨a*b,?_⟩
    rw [hb,Nat.cast_mul,← mul_assoc,ha]
    push_cast
    rfl
  choose! a ha using ht
  refine ⟨∑ j ∈ range (i+1), a j,?_⟩
  rw [Weights.prefixSum,Rat.cast_sum,sum_mul,Int.cast_sum]
  exact sum_congr rfl ha

end BoundaryDomains.Discount
