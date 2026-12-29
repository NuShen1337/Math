import Statement.Bounds.Bridge.PortColumnData
import Theoretical.Bounds.Reserve.BridgeSize
import Theoretical.Bounds.EdgeColors.ScalarBudget

/-! # Changing the tolerance by a constant also at zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem window_ge (ht : 1 ≤ t) (he : 0 ≤ e) (he' : e ≤ 1) : 1 ≤ window t e := by
  unfold window
  split
  · exact ht
  · next h => exact le_min ht ((one_le_div (he.lt_of_ne (Ne.symm h))).mpr he')

theorem window_lower (ht : 1 ≤ t) (he : 0 ≤ e) (ha : 1 ≤ a) :
    window t e ≤ a * window t (a * e) := by
  have ha₀ := zero_lt_one.trans_le ha
  have ht₀ := zero_lt_one.trans_le ht
  have h' := le_mul_of_one_le_left ht₀.le ha
  by_cases h : e = 0
  · simpa [window,h] using h'
  have he₀ := he.lt_of_ne (Ne.symm h)
  simp only [window,ite_eq_right h,ite_eq_right (mul_ne_zero ha₀.ne' h)]
  rw [mul_min_of_nonneg _ _ ha₀.le]
  have hdiv : a * (1/(a*e)) = 1/e := by field_simp
  rw [hdiv]
  exact min_le_min h' le_rfl

theorem window_upper (ht : 1 ≤ t) (he : 0 ≤ e) (ha : 0 < a) (ha' : a ≤ 1) :
    a * window t (a * e) ≤ window t e := by
  have ht₀ := zero_lt_one.trans_le ht
  have h' := mul_le_of_le_one_left ht₀.le ha'
  by_cases h : e = 0
  · simpa [window,h] using h'
  have he₀ := he.lt_of_ne (Ne.symm h)
  simp only [window,ite_eq_right h,ite_eq_right (mul_ne_zero ha.ne' h)]
  rw [mul_min_of_nonneg _ _ ha.le]
  have hdiv : a * (1/(a*e)) = 1/e := by field_simp
  rw [hdiv]
  exact min_le_min h' le_rfl

end BoundaryDomains.Bounds.Port
