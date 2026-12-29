import Paper.Bounds.ResourceOrder.AffineResource

/-! # Affine transfer for costs whose infima need not be attained -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {z t w s b c : ℝ} {f g : ℝ → ℝ}

/-- With positive slope the change of units commutes with an infimum,
even for the empty feasible set. -/
theorem affine_upper_real (hc : 0 < c)
    (read : ∀ y, B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.cost x ≤ c*B.cost y+b) :
    A.actual z t ≤ (c:EReal)*B.actual w s+(b:EReal) := by
  have h := B.affine_lower A hc read
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hc) (EReal.coe_ne_top c),
    EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot b)) (Or.inl (EReal.coe_ne_top b))] at h
  exact h

theorem affine_reverse_real (hc : 0 < c)
    (read : ∀ w s y, B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ f w ∧ g s ≤ A.score x ∧ A.cost x ≤ c*B.cost y+b) (z t : ℝ) :
    A.actual z t ≤ ⨅ w : ℝ, ⨅ s : ℝ, ⨅ _ : f w ≤ z, ⨅ _ : t ≤ g s,
      (c:EReal)*B.actual w s+(b:EReal) := by
  refine le_iInf fun w => le_iInf fun s => le_iInf fun hw => le_iInf fun hs =>
    A.affine_upper_real B hc (fun y hy hv => ?_)
  obtain ⟨x,he,hu,hx⟩ := read w s y hy hv
  exact ⟨x,he.trans hw,hs.trans hu,hx⟩

end BoundaryDomains.Bounds.Experiment
