import Paper.Bounds.ResourceOrder.OpenProfiles

/-! # Two failures of inversion and an open minimum -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

theorem inverse_counterexample :
    (approaching (fun _ => 1)).value 1 0 = (1:ℝ) ∧
    (approaching (fun _ => 1)).closed 0 1 = (1:ℝ) ∧
    (approaching (fun _ => 1)).actual 0 1 = ⊤ := by
  exact ⟨unit_sup,unit_closed,approaching_fails _⟩

theorem all_order_counterexample :
    let A := approaching (fun j => (j:ℝ)+1)
    (⨆ j, (A.score j:EReal)) = ⨆ x, (exactOne.score x:EReal) ∧
    A.actual 0 1 = ⊤ ∧ exactOne.actual 0 1 = (1:ℝ) := by
  refine ⟨?_,approaching_fails _,one_exact⟩
  rw [approaching_scores]
  simp [exactOne]

theorem open_certificate :
    necessaryBudget Set.univ id 1 0 = (1:ℝ) ∧
    openCost.actual 0 1 = (1:ℝ) ∧
    (⨅ j, (openCost.cost j:EReal)) = (1:ℝ) ∧
    ∀ j, openCost.error j ≤ 0 ∧ 1 ≤ openCost.score j ∧ 1 < openCost.cost j := by
  have hn (j : ℕ) : 1 < openCost.cost j := by
    change (1:ℝ) < 1+1/((j:ℝ)+1)
    exact lt_add_of_pos_right _ (by positivity)
  have h := openCost.certificate (z:=0) (t:=1) (D:=Set.univ) (fun _ : Unit => 1)
    id openCost.cost 1 0 (fun _ => Set.mem_univ _)
    (fun j _ _ => ⟨(),by simpa using (hn j).le⟩) (fun _ => le_rfl)
    (fun j => ⟨j,le_rfl,le_rfl,le_rfl⟩)
  rw [open_cost_actual] at h
  refine ⟨le_antisymm h.1 ?_,open_cost_actual,le_antisymm ?_ h.2,
    fun j => ⟨le_rfl,le_rfl,hn j⟩⟩
  · exact le_iInf fun b => le_iInf fun _ => le_iInf fun hb =>
      EReal.coe_le_coe_iff.mpr (by simpa using hb)
  · simpa [actual,openCost] using open_cost_actual.le

end BoundaryDomains.Bounds.Experiment
