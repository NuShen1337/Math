import Statement.Bounds.Spectra.CostData

/-! # The two inverse budgets, and certificates for a successful witness -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X : Type*} (A : Experiment X) {x : X} {z t b η : ℝ}

theorem score_le_value (hc : A.cost x ≤ b) (he : A.error x ≤ z) :
    ↑(A.score x) ≤ A.value b z :=
  le_iSup_of_le x (le_iSup_of_le hc (le_iSup_of_le he le_rfl))

theorem actual_le_cost (he : A.error x ≤ z) (hs : t ≤ A.score x) :
    A.actual z t ≤ A.cost x :=
  iInf_le_of_le x (iInf_le_of_le he (iInf_le_of_le hs le_rfl))

theorem value_iff :
    (t : EReal) ≤ A.value b z ↔
      ∀ η : ℝ, 0 < η → ∃ x, A.cost x ≤ b ∧ A.error x ≤ z ∧ t-η < A.score x := by
  constructor
  · intro h η hη
    have hs := (EReal.coe_lt_coe_iff.mpr (sub_lt_self t hη)).trans_le h
    simpa only [value,lt_iSup_iff,exists_prop,EReal.coe_lt_coe_iff] using hs
  · intro h
    by_contra! hf
    obtain ⟨s,hls,hst⟩ := EReal.exists_between_coe_real hf
    obtain ⟨x,hc,he,hs⟩ := h (t-s) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hst))
    have hu := EReal.coe_lt_coe_iff.mp ((A.score_le_value hc he).trans_lt hls)
    linarith

theorem closed_le_actual (z t : ℝ) : A.closed z t ≤ A.actual z t := by
  refine le_iInf fun x => le_iInf fun he => le_iInf fun hs => ?_
  exact iInf_le_of_le (A.cost x)
    (iInf_le_of_le ((EReal.coe_le_coe_iff.mpr hs).trans (A.score_le_value le_rfl he)) le_rfl)

theorem inverse_slack (z t : ℝ) (hη : 0 < η) :
    A.actual z (t-η) ≤ A.closed z t ∧ A.closed z t ≤ A.actual z t := by
  refine ⟨le_iInf fun b => le_iInf fun h => ?_, A.closed_le_actual z t⟩
  obtain ⟨x,hc,he,hs⟩ := (A.value_iff.mp h) η hη
  exact (A.actual_le_cost he hs.le).trans (EReal.coe_le_coe_iff.mpr hc)

/-- Equality needs an optimizer at qualifying budgets only. -/
theorem attained_inverse (z t : ℝ)
    (att : ∀ b : ℝ, (t : EReal) ≤ A.value b z →
      ∃ x, A.cost x ≤ b ∧ A.error x ≤ z ∧ (A.score x : EReal) = A.value b z) :
    A.closed z t = A.actual z t := by
  refine le_antisymm (A.closed_le_actual z t) (le_iInf fun b => le_iInf fun h => ?_)
  obtain ⟨x,hc,he,hs⟩ := att b h
  rw [← hs] at h
  exact (A.actual_le_cost he (EReal.coe_le_coe_iff.mp h)).trans (EReal.coe_le_coe_iff.mpr hc)

theorem inverse_closure (z t : ℝ) :
    A.closed z t = ⨆ η : ℝ, ⨆ _ : 0 < η, A.actual z (t-η) := by
  refine le_antisymm ?_ (iSup_le fun η => iSup_le fun hη => (A.inverse_slack z t hη).1)
  by_contra! h
  obtain ⟨b,hl,hb⟩ := EReal.exists_between_coe_real h
  have ht : (t : EReal) ≤ A.value b z := by
    apply A.value_iff.mpr
    intro η hη
    have hη' := half_pos hη
    have hcost := ((le_iSup_of_le (η/2) (le_iSup_of_le hη' le_rfl)).trans_lt hl)
    simp only [actual,iInf_lt_iff,exists_prop,EReal.coe_lt_coe_iff] at hcost
    obtain ⟨x,he,hs,hc⟩ := hcost
    exact ⟨x,hc.le,he,by linarith⟩
  exact hb.not_ge (iInf_le_of_le b (iInf_le_of_le ht le_rfl))

/-- The lower map may depend on the particular successful witness. No
restriction on the construction of other witnesses is needed. -/
theorem certificate {Y W : Type*} {D : Set ℝ}
    (measure : Y → ℝ) (f : ℝ → ℝ) (g : W → ℝ) (l u : ℝ)
    (allowed : ∀ x, A.cost x ∈ D)
    (read : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, measure y ≤ f (A.cost x) + u)
    (lower : ∀ y, l ≤ measure y)
    (build : ∀ w, ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.cost x ≤ g w) :
    necessaryBudget D f l u ≤ A.actual z t ∧
      A.actual z t ≤ ⨅ w : W, (g w : EReal) := by
  constructor
  · refine le_iInf fun x => le_iInf fun he => le_iInf fun hs => ?_
    obtain ⟨y,hy⟩ := read x he hs
    exact iInf_le_of_le (A.cost x) (iInf_le_of_le (allowed x)
      (iInf_le_of_le (sub_le_iff_le_add.mpr ((lower y).trans hy)) le_rfl))
  · refine le_iInf fun w => ?_
    obtain ⟨x,he,hs,hc⟩ := build w
    exact (A.actual_le_cost he hs).trans (EReal.coe_le_coe_iff.mpr hc)

end BoundaryDomains.Bounds.Experiment
