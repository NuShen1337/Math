import Paper.Bounds.ResourceOrder.IntegerInverse

/-! # Forward and reverse affine comparisons at different scales -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {z t w s b c : ℝ} {f g : ℝ → ℝ}

theorem affine_lower (hc : 0 < c)
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ w ∧ s ≤ B.score y ∧ B.cost y ≤ c*A.cost x+b) :
    (B.actual w s - (b:EReal))/(c:EReal) ≤ A.actual z t := by
  refine le_iInf fun x => le_iInf fun he => le_iInf fun hs => ?_
  obtain ⟨y,hy,hv,hb⟩ := move x he hs
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hc) (EReal.coe_ne_top c),
    EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot b)) (Or.inl (EReal.coe_ne_top b))]
  exact (B.actual_le_cost hy hv).trans (by
    rw [← EReal.coe_mul,← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hb)

theorem affine_upper (hi : ∀ y, ∃ d : ℕ, B.cost y = d) (hc : 0 < c)
    (read : ∀ y, B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.cost x ≤ c*B.cost y+b) :
    A.actual z t ≤ (c:EReal)*B.actual w s+(b:EReal) := by
  by_cases hw : ∃ y, B.error y ≤ w ∧ s ≤ B.score y
  · obtain ⟨y,hy,hv,ha⟩ := B.integer_minimum hi hw
    obtain ⟨x,he,hs,hb⟩ := read y hy hv
    rw [ha,← EReal.coe_mul,← EReal.coe_add]
    exact (A.actual_le_cost he hs).trans (EReal.coe_le_coe_iff.mpr hb)
  · rw [B.no_solution hw,EReal.coe_mul_top_of_pos hc,add_comm,EReal.coe_add_top]
    exact le_top

theorem affine_reverse (hi : ∀ y, ∃ d : ℕ, B.cost y = d) (hc : 0 < c)
    (read : ∀ w s y, B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ f w ∧ g s ≤ A.score x ∧ A.cost x ≤ c*B.cost y+b) (z t : ℝ) :
    A.actual z t ≤ ⨅ w : ℝ, ⨅ s : ℝ, ⨅ _ : f w ≤ z, ⨅ _ : t ≤ g s,
      (c:EReal)*B.actual w s+(b:EReal) := by
  refine le_iInf fun w => le_iInf fun s => le_iInf fun hw => le_iInf fun hs =>
    A.affine_upper B hi hc (fun y hy hv => ?_)
  obtain ⟨x,he,hu,hx⟩ := read w s y hy hv
  exact ⟨x,he.trans hw,hs.trans hu,hx⟩

theorem read_bound (hi : ∀ y, ∃ d : ℕ, B.cost y = d)
    (read : ∀ y, B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.cost x ≤ B.cost y) :
    A.actual z t ≤ B.actual w s := by
  have h : A.actual z t ≤ ((1:ℝ):EReal)*B.actual w s+((0:ℝ):EReal) := by
    refine A.affine_upper B hi one_pos (fun y hy hv => ?_)
    simpa only [one_mul,add_zero] using read y hy hv
  simpa using h

end BoundaryDomains.Bounds.Experiment
