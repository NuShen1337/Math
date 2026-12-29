import Paper.Foundations.Resources.FamilyUniform

/-! # A common positive window for every cap and replacement by an attained optimum -/

noncomputable section
namespace BoundaryDomains.Family

open Filter Topology

variable (A : Family) {X : Type*} (R : Measurements X)

theorem common_window :
    A.boundedValue = A.limitValue ↔ ∀ η : ℝ, 0 < η → ∃ w : ℝ, 0 < w ∧
      ∀ d z, 0 < z → z ≤ w → A.f d z ≤ A.localLimit d + η := by
  constructor
  · intro he η hη
    obtain ⟨w,hw,h⟩ := ((eventually_mem_nhdsWithin).and
      (A.uniform_comparison.1.eventually (gt_mem_nhds
        (show A.limitValue - A.boundedValue < η by linarith)))).exists
    change 0 < w at hw
    refine ⟨w,hw,fun d z hz hzw => (A.window d hz.le hw.le hzw).trans ?_⟩
    have hd : A.f d w - A.localLimit d ≤ A.gain A.localLimit w :=
      le_ciSup (A.gain_bdd A.local_mono hw.le) d
    linarith
  intro h
  apply A.three_values.2.antisymm
  by_contra! he
  obtain ⟨w,hw,hd⟩ := h _ (half_pos (sub_pos.mpr he))
  have hg : A.allOrders w ≤ A.boundedValue+(A.limitValue-A.boundedValue)/2 :=
    ciSup_le fun d => (hd d w hw le_rfl).trans (add_le_add_left (A.local_le_bounded d) _)
  linarith [A.limit_le hw]

theorem replace_under_cap (he : A.boundedValue = A.limitValue)
    (hc : ∀ d, ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ 0 ∧ R.score x = A.localLimit d)
    (hv : ∀ d z, 0 < z → ∀ x, R.cost x ≤ d+1 → R.error x ≤ z → R.score x ≤ A.f d z)
    (η : ℝ) (hη : 0 < η) : ∃ w : ℝ, 0 < w ∧
      ∀ d z, 0 < z → z ≤ w → ∀ x, R.cost x ≤ d+1 → R.error x ≤ z →
        ∃ y, R.cost y ≤ d+1 ∧ R.error y ≤ 0 ∧ R.score x - η ≤ R.score y := by
  obtain ⟨w,hw,h⟩ := A.common_window.mp he η hη
  refine ⟨w,hw,?_⟩
  intro d z hz hwz x hx he'
  obtain ⟨y,hy,he'',hs⟩ := hc d
  exact ⟨y,hy,he'',sub_le_iff_le_add.mpr ((hv d z hz x hx he').trans
    ((h d z hz hwz).trans_eq (congrArg (· + η) hs.symm)))⟩

end BoundaryDomains.Family
