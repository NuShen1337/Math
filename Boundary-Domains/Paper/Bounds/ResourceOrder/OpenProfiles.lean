import Statement.Bounds.ResourceOrder.GapProfiles
import Paper.Bounds.ResourceOrder.IntegerInverse

/-! # Unattained scores at one budget and after releasing the cap -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable (c : ℕ → ℝ)

theorem approaching_fails : (approaching c).actual 0 1 = ⊤ := by
  apply no_solution
  rintro ⟨j,_,h⟩
  change (1:ℝ) ≤ 1-1/((j:ℝ)+1) at h
  have : 0 < 1/((j:ℝ)+1) := by positivity
  linarith

theorem approaching_scores :
    (⨆ j, ((approaching c).score j:EReal)) = (1:ℝ) := by
  apply le_antisymm
  · refine iSup_le fun j => EReal.coe_le_coe_iff.mpr ?_
    exact sub_le_self _ (by positivity)
  · by_contra! h
    obtain ⟨a,ha,hb⟩ := EReal.exists_between_coe_real h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb))
    have hx := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt
      (le_iSup (fun j => ((approaching c).score j:EReal)) n) ha)
    dsimp [approaching] at hx
    linarith

theorem unit_sup : (approaching (fun _ => 1)).value 1 0 = (1:ℝ) := by
  have h := approaching_scores (fun _ => 1)
  simpa [value,approaching] using h

theorem unit_closed : (approaching (fun _ => 1)).closed 0 1 = (1:ℝ) := by
  apply le_antisymm
  · exact iInf_le_of_le (1:ℝ) (iInf_le_of_le unit_sup.ge le_rfl)
  · refine le_iInf fun b => le_iInf fun h => ?_
    obtain ⟨j,hj,_⟩ := (value_iff _).mp h 1 one_pos
    exact EReal.coe_le_coe_iff.mpr hj

theorem one_exact : exactOne.actual 0 1 = (1:ℝ) := by
  have h : exactOne.actual 0 1 ≤ (exactOne.cost ():EReal) :=
    exactOne.actual_le_cost (x:=()) le_rfl le_rfl
  exact le_antisymm h (le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_rfl)

theorem open_cost_actual : openCost.actual 0 1 = (1:ℝ) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,hb⟩ := EReal.exists_between_coe_real h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha))
    have hx : (a:EReal) < (openCost.cost n:EReal) :=
      hb.trans_le (openCost.actual_le_cost (x:=n) le_rfl le_rfl)
    have hy := EReal.coe_lt_coe_iff.mp hx
    dsimp [openCost] at hy
    linarith
  · refine le_iInf fun j => le_iInf fun _ => le_iInf fun _ => EReal.coe_le_coe_iff.mpr ?_
    exact le_add_of_nonneg_right (by positivity)

end BoundaryDomains.Bounds.Experiment
