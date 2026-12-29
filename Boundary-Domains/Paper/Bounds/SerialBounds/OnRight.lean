import Paper.Bounds.SerialBounds.Exchange

/-! # Right-continuous conversion costs and the minimum at integer cost -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y Z : Type*} (A : Experiment X) (B : Experiment Y) (C : Experiment Z)
  {z t b : ℝ} {f k h l : ℝ → ℝ → ℝ} {g p : ℝ → ℝ}

open Filter Topology

theorem right_budget
    (ab : ∀ D z t x, A.cost x ≤ D → A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.cost y ≤ f D z ∧ B.error y ≤ g z ∧ h t z ≤ B.score y)
    (ha : A.actual z t = (b:EReal)) (hf : ContinuousWithinAt (fun D => f D z) (Set.Ioi b) b) :
    B.actual (g z) (h t z) ≤ (f b z:EReal) := by
  by_contra! hu
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hu
  have hb := hf.tendsto.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hc))
  obtain ⟨D,hD,hd⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi b)).and hb).exists
  have hh : B.actual (g z) (h t z) ≤ (f D z:EReal) :=
    (A.open_budget B ab ha).trans (iInf_le_of_le D (iInf_le_of_le hD le_rfl))
  exact hc'.not_ge (hh.trans (EReal.coe_le_coe_iff.mpr (le_of_lt hd)))

theorem integer_minimum (hi : ∀ x, ∃ d : ℕ, A.cost x = d)
    (hw : ∃ x, A.error x ≤ z ∧ t ≤ A.score x) :
    ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.actual z t = (A.cost x:EReal) := by
  classical
  have h : ∃ d : ℕ, ∃ x, A.error x ≤ z ∧ t ≤ A.score x ∧ A.cost x = d := by
    obtain ⟨x,he,hs⟩ := hw
    obtain ⟨d,hd⟩ := hi x
    exact ⟨d,x,he,hs,hd⟩
  obtain ⟨x,he,hs,hx⟩ := Nat.find_spec h
  refine ⟨x,he,hs,le_antisymm (A.actual_le_cost he hs)
    (le_iInf fun y => le_iInf fun hy => le_iInf fun ht => ?_)⟩
  obtain ⟨d,hd⟩ := hi y
  have hle := Nat.find_min' h (show ∃ y, A.error y ≤ z ∧ t ≤ A.score y ∧ A.cost y = d from
    ⟨y,hy,ht,hd⟩)
  rw [hx,hd,EReal.coe_le_coe_iff]
  exact_mod_cast hle

end BoundaryDomains.Bounds.Experiment
