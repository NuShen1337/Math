import Statement.Inverse.Discount.DiscountData

/-! # Convergence of weighted bounded streams -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable {u : ℕ → ℝ}

theorem ratio_nonneg (s : ℝ) : 0 ≤ ratio s := by unfold ratio; positivity

theorem ratio_small (hs : 0 < s) (ht : s < 1) : ratio s < 1/2 := by
  unfold ratio
  nlinarith

theorem weight_nonneg (s : ℝ) (t : ℕ) : 0 ≤ weightAt s t :=
  div_nonneg (pow_nonneg (ratio_nonneg _) _) (by norm_num)

theorem weight_upper (hs : 0 < s) (ht : s < 1) (t : ℕ) :
    weightAt s t ≤ (1/2)^t/2 :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (ratio_nonneg _) (ratio_small hs ht).le _)
    (by norm_num)

theorem weight_sum (hs : 0 < s) (ht : s < 1) :
    HasSum (weightAt s) (1/(2-s^2)) := by
  have ha := hasSum_geometric_of_lt_one (ratio_nonneg s) ((ratio_small hs ht).trans (by norm_num))
  rw [show 1/(2-s^2)=(1-ratio s)⁻¹/2 from ?_]
  · exact ha.div_const 2
  unfold ratio
  rw [div_eq_mul_inv,one_mul,div_eq_mul_inv,← mul_inv]
  congr 1
  ring

theorem UnitStream.compl (h : UnitStream u) : UnitStream (fun t => 1-u t) :=
  fun t => ⟨sub_nonneg.mpr (h t).2,sub_le_self _ (h t).1⟩

theorem UnitStream.sums (h : UnitStream u) (hs : 0 < s) (ht : s < 1) :
    HasSum (fun t => weightAt s t * u t) (series s u) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun t => mul_nonneg (weight_nonneg _ _) (h t).1)
    (fun t => mul_le_of_le_one_right (weight_nonneg _ _) (h t).2) (weight_sum hs ht).summable

theorem UnitStream.debit_eq (h : UnitStream u) (hs : 0 < s) (ht : s < 1) :
    debit s u = 1/(2-s^2) - series s u := by
  apply HasSum.tsum_eq
  simpa only [mul_sub,mul_one] using (weight_sum hs ht).sub (h.sums hs ht)

end BoundaryDomains.Controller
