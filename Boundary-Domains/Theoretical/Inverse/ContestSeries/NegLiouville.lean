import Statement.Inverse.DiscountCode.NewPriceData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reflection in a rational endpoint for the two complementary gaps -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem reflected_liouville (h : Liouville x) : Liouville (4-x) := by
  intro n
  obtain ⟨a,b,hb,he,hd⟩ := h n
  have hn : (b:ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hb).ne'
  have hv : ((4*b-a:ℤ):ℝ)/b=4-(a:ℝ)/b := by
    push_cast
    field_simp
  refine ⟨4*b-a,b,hb,?_,?_⟩
  · rw [hv]
    exact fun hx => he (by linarith)
  rw [hv,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hd

end BoundaryDomains.Discount
