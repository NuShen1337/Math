import Paper.Bounds.Profiles.InverseCost

/-! # Composing witness conversions and charging an open cost endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y Z : Type*} (A : Experiment X) (B : Experiment Y) (C : Experiment Z)
  {z t b : ℝ} {f k h l : ℝ → ℝ → ℝ} {g p : ℝ → ℝ}

theorem serial_witness
    (ab : ∀ D z t x, A.cost x ≤ D → A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.cost y ≤ f D z ∧ B.error y ≤ g z ∧ h t z ≤ B.score y)
    (bc : ∀ D z t y, B.cost y ≤ D → B.error y ≤ z → t ≤ B.score y →
      ∃ w, C.cost w ≤ k D z ∧ C.error w ≤ p z ∧ l t z ≤ C.score w)
    (D z t : ℝ) (x : X) (hd : A.cost x ≤ D) (he : A.error x ≤ z) (hs : t ≤ A.score x) :
    ∃ w, C.cost w ≤ k (f D z) (g z) ∧ C.error w ≤ p (g z) ∧
      l (h t z) (g z) ≤ C.score w := by
  obtain ⟨y,hy,hg,hh⟩ := ab D z t x hd he hs
  exact bc _ _ _ y hy hg hh

theorem near_cost (ha : A.actual z t = (b:EReal)) {D : ℝ} (hd : b < D) :
    ∃ x, A.cost x < D ∧ A.error x ≤ z ∧ t ≤ A.score x := by
  have h : A.actual z t < (D:EReal) := ha.trans_lt (EReal.coe_lt_coe_iff.mpr hd)
  simp only [actual,iInf_lt_iff,exists_prop,EReal.coe_lt_coe_iff] at h
  obtain ⟨x,he,hs,hc⟩ := h
  exact ⟨x,hc,he,hs⟩

theorem open_budget
    (ab : ∀ D z t x, A.cost x ≤ D → A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.cost y ≤ f D z ∧ B.error y ≤ g z ∧ h t z ≤ B.score y)
    (ha : A.actual z t = (b:EReal)) :
    B.actual (g z) (h t z) ≤ ⨅ D : ℝ, ⨅ _ : b < D, (f D z:EReal) := by
  refine le_iInf fun D => le_iInf fun hD => ?_
  obtain ⟨x,hx,he,hs⟩ := A.near_cost ha hD
  obtain ⟨y,hy,hg,hh⟩ := ab D z t x hx.le he hs
  exact (B.actual_le_cost hg hh).trans (EReal.coe_le_coe_iff.mpr hy)

end BoundaryDomains.Bounds.Experiment
