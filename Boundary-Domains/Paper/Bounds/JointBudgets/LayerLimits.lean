import Paper.Bounds.JointBudgets.RisingBounds
import Paper.Bounds.JointBudgets.ExactSchedule

/-! # Constructing a monotone denominator sequence for the middle endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

theorem isolated_sequence (E : V → V → Prop) :
    ∃ u : ℕ → ℝ, StrictAnti u ∧ Tendsto u atTop (𝓝[>] 0) ∧
      ∀ j, 0 < u j ∧ u j ≤ 1 ∧ ∀ d ≤ j+1, feasible .real E d (u j) = feasible .real E d 0 := by
  choose δ hp h using (fun j : ℕ => uniform_isolation (Or.inl rfl) E (j+1))
  let x (i : ℕ) := 1/δ i
  let s (j : ℕ) := ∑ i ∈ Finset.range (j+1), x i
  let v (j : ℕ) := (j:ℝ) + 1 + s j
  let u (j : ℕ) := 1/v j
  have hx (j : ℕ) : 0 < x j := one_div_pos.mpr (hp j)
  have hs (j : ℕ) : 0 < s j := (hx j).trans_le (positive_sum hx j)
  have hv (j : ℕ) : 1 ≤ v j := by unfold v; linarith [hs j,Nat.cast_nonneg (α := ℝ) j]
  have hv' (j : ℕ) : 0 < v j := zero_lt_one.trans_le (hv j)
  have hu (j : ℕ) : 0 < u j := one_div_pos.mpr (hv' j)
  refine ⟨u,strictAnti_nat_of_succ_lt ?_,decay hu ?_,?_⟩
  · intro j
    apply one_div_lt_one_div_of_lt (hv' j)
    have hstep : s (j+1) = s j + x (j+1) := Finset.sum_range_succ x (j+1)
    unfold v
    rw [hstep,Nat.cast_add,Nat.cast_one]
    linarith [hx (j+1)]
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact one_div_le_one_div_of_le (by positivity) (by unfold v; linarith [hs j])
  · intro j
    have ht : u j < δ j := by
      have hxv : x j < v j := by
        unfold v s
        linarith [positive_sum hx j,Nat.cast_nonneg (α := ℝ) j]
      simpa [x,u] using one_div_lt_one_div_of_lt (hx j) hxv
    exact ⟨hu j,(div_le_self zero_le_one (hv j)),h j (u j) (hu j).le ht⟩

theorem isolated_limit (E : V → V → Prop) :
    ∃ (b : ℕ → ℕ) (u : ℕ → ℝ), StrictMono b ∧ StrictAnti u ∧
      Tendsto b atTop atTop ∧ Tendsto u atTop (𝓝[>] 0) ∧
      (∀ j, allowance (Fintype.card V) (j+1) (u j) ≤ b j) ∧
      (∀ j, budgetValue E (j+1:ℕ) (b j) (u j) = capped .real E (j+1) 0) ∧
      Tendsto (fun j => budgetValue E (j+1:ℕ) (b j) (u j)) atTop (𝓝 (strict .complex E)) := by
  obtain ⟨u,hu,ht,h⟩ := isolated_sequence E
  let a (j : ℕ) := allowance (Fintype.card V) (j+1) (u j)
  let b (j : ℕ) := ∑ i ∈ Finset.range (j+1), (a i + 1)
  have hb : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold b
    rw [Finset.sum_range_succ _ (j+1)]
    omega
  have hc (j : ℕ) : a j ≤ b j := (Nat.le_succ _).trans
    (Finset.single_le_sum (f := fun i => a i + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hD : StrictMono (fun j : ℕ => j+1) := fun _ _ h => Nat.add_lt_add_right h 1
  refine ⟨b,u,hb,hu,hb.tendsto_atTop,ht,hc,?_,?_⟩
  · exact fun j => middle_value (Nat.succ_pos _) (h j).1 (h j).2.1 (h j).2.2 (hc j)
  · exact middle_schedule E hD.tendsto_atTop (Eventually.of_forall fun j =>
      ⟨(h j).1,(h j).2.1,(h j).2.2,hc j⟩)

end BoundaryDomains.Bounds.JointBudget
