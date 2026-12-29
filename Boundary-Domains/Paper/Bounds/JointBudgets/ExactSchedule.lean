import Paper.Bounds.JointBudgets.GridSchedule

/-! # The strict rational and isolated real budget limits -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

variable {D b : ℕ → ℕ} {u : ℕ → ℝ}

theorem strict_schedule (E : V → V → Prop)
    (hD : Tendsto D atTop atTop) (hb : Tendsto b atTop atTop)
    (hv : ∀ᶠ j in atTop, 0 ≤ u j ∧ (b j:ℝ)*u j < 1) :
    Tendsto (fun j => budgetValue E (D j) (b j) (u j)) atTop (𝓝 (strict .rational E)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨_,⟨d,hd,P,hp,rfl⟩,h⟩ :=
      exists_lt_of_lt_csSup (spectrum_nonempty .rational E (show (0:ℝ) ≤ 0 from le_rfl)) ha
    obtain ⟨k,hk⟩ := hp.clearing_denominator
    filter_upwards [hv,hD.eventually (eventually_ge_atTop d),
      hb.eventually (eventually_ge_atTop k)] with j hj hd' hb'
    exact h.trans_le ((hp.widen hj.1).le_budget hd (ENat.natCast_le_natCast.mpr hd')
      (ENat.natCast_le_natCast.mpr hb') hk)
  · intro a ha
    filter_upwards [hv] with j hj
    rw [budget_exact E _ _ hj.1 hj.2]
    exact (budget_mono E le_top le_top le_rfl).trans_lt
      ((unlimited_budget E le_rfl).trans_lt ha)

theorem middle_schedule (E : V → V → Prop) (hD : Tendsto D atTop atTop)
    (hv : ∀ᶠ j in atTop, 0 < u j ∧ u j ≤ 1 ∧
      (∀ d ≤ D j, feasible .real E d (u j) = feasible .real E d 0) ∧
      allowance (Fintype.card V) (D j) (u j) ≤ b j) :
    Tendsto (fun j => budgetValue E (D j) (b j) (u j)) atTop (𝓝 (strict .complex E)) := by
  unfold strict
  rw [← real_eq_complex E le_rfl]
  refine ((capped_tendsto .real E le_rfl).comp hD).congr' ?_
  filter_upwards [hv,hD.eventually (eventually_gt_atTop 0)] with j hj hd
  exact (middle_value hd hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).symm

end BoundaryDomains.Bounds.JointBudget
