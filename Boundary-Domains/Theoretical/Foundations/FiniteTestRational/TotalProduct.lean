import Theoretical.Foundations.FiniteTestRational.ElementSplit

/-! # Coefficients in the product of shifted eigenvalues -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem product_shift (x : V → ℝ) (s : Finset V) (r : ℝ) :
    (∏ i ∈ s, (x i + r)) =
      ∑ k ∈ range (s.card+1), elementary x s k * r^(s.card-k) := by
  rw [Finset.prod_add,Finset.sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [elementary,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  rw [prod_const,card_sdiff_of_subset hs,hc]

theorem product_positive (x : V → ℝ) (s : Finset V) {r : ℝ} (hr : 0 < r)
    (h : ∀ k < s.card, 0 ≤ elementary x s (k+1)) : 0 < ∏ i ∈ s, (x i + r) := by
  rw [product_shift]
  refine sum_pos' ?_ ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
  · intro k hk
    refine mul_nonneg ?_ (pow_nonneg hr.le _)
    rcases k with _|k
    · exact (elementary_zero x s).symm ▸ zero_le_one
    · exact h k (Nat.lt_of_succ_lt_succ (mem_range.mp hk))
  · rw [elementary_zero,one_mul]
    exact pow_pos hr _

end BoundaryDomains.FiniteTest
