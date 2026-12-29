import Paper.Bounds.WindowPadding.FixedGridPad

/-! # The capped rational loss with the same denominator budget on both sides -/

noncomputable section
namespace BoundaryDomains.Bounds.WindowPadding

open Matrix GridCost
open scoped ENat

variable {V : Type*} {E : V → V → Prop} {z : ℝ} {d m b c B D k r : ℕ}
  {P : Table V m} {Q : Table V r}

variable [Fintype V]

theorem rational_loss (E : V → V → Prop) (hd : 0 < d) (hD : 0 < D)
    (hB : 0 < B) (hz : 0 ≤ z) :
    0 ≤ budgetValue E d B z - fixedOptimum E d B z ∧
    budgetValue E D B z - fixedOptimum E d B z ≤ (Fintype.card V:ℝ)*(D-1:ℝ)/d := by
  refine ⟨sub_nonneg.mpr (grid_below_budget E hd hB hz),sub_le_iff_le_add.mpr ?_⟩
  have h₁ : 0 ≤ (D:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hD)
  refine budget_le (add_nonneg (by positivity) (grid_nonnegative E d hB hz)) ?_
  intro m hm hmb b hb T ht hc
  refine sub_le_iff_le_add.mp ((witness_error hz ht
    (ENat.natCast_le_natCast.mp hb) hc hm hd).trans ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (Nat.mod_lt d hm).trans_le (ENat.natCast_le_natCast.mp hmb)

end BoundaryDomains.Bounds.WindowPadding
