import Paper.Bounds.JointBudgets.SoftSchedule

/-! # Squeezing a positive sequence by the reciprocal budget -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology

theorem decay {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hb : ∀ᶠ j in atTop, u j ≤ 1/(j:ℝ)) :
    Tendsto u atTop (𝓝[>] 0) := by
  have ht : Tendsto (fun j : ℕ => (1:ℝ)/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun j => (hu j).le) hb,Eventually.of_forall hu⟩

theorem positive_sum {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (j : ℕ) :
    a j ≤ ∑ i ∈ Finset.range (j+1), a i :=
  Finset.single_le_sum (fun i _ => (ha i).le) (Finset.mem_range.mpr (Nat.lt_succ_self j))

end BoundaryDomains.Bounds.JointBudget
