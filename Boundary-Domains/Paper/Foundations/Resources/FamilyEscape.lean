import Theoretical.Foundations.Tables.FamilyLimits

/-! # Which targets force the budget to diverge? -/

noncomputable section
namespace BoundaryDomains.Family

variable {X : Type*} (A : Family) (R : Measurements X)
  (h : ∀ d z, 0 < z → IsLUB {s | ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ z ∧ R.score x = s}
      (A.f d z))

include h

theorem uniform_witness {t : ℝ} (ht : t < A.boundedValue) :
    ∃ d : ℕ, ∀ z : ℝ, 0 < z → ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ z ∧ t ≤ R.score x := by
  obtain ⟨d,hd⟩ := A.below_bounded ht
  refine ⟨d,fun z hz => ?_⟩
  obtain ⟨_,⟨x,hc,he,rfl⟩,hs,_⟩ := (h d z hz).exists_between (hd.trans_le (A.local_le d hz))
  exact ⟨x,hc,he,hs.le⟩

theorem escape_interval :
    Set.Ioo A.boundedValue A.limitValue ⊆ R.escape ∧
      R.escape ⊆ Set.Icc A.boundedValue A.limitValue := by
  constructor
  · rintro t ⟨hl,hu⟩
    constructor
    · intro z hz
      obtain ⟨d,hd⟩ := A.below_allOrders (hu.trans_le (A.limit_le hz))
      obtain ⟨_,⟨x,_,he,rfl⟩,hs,_⟩ := (h d z hz).exists_between hd
      exact ⟨x,he,hs.le⟩
    · intro d
      obtain ⟨z,hz,hd⟩ := A.local_window ((A.local_le_bounded d).trans_lt hl)
      refine ⟨z,hz,fun x hc he => ?_⟩
      exact lt_of_le_of_lt ((h d z hz).1 ⟨x,hc,he,rfl⟩) hd
  · rintro t ⟨ex,esc⟩
    constructor
    · by_contra! ht
      obtain ⟨d,hd⟩ := A.uniform_witness R h ht
      obtain ⟨z,hz,fail⟩ := esc d
      obtain ⟨x,hc,he,hs⟩ := hd z hz
      exact (fail x hc he).not_ge hs
    · refine le_ciInf fun z => ?_
      obtain ⟨x,he,hs⟩ := ex z z.property
      exact hs.trans (((h (R.cost x) _ z.property).1
        ⟨x,Nat.le_succ _,he,rfl⟩).trans (A.le_allOrders _ z.property.le))

theorem escape_diameter :
    Metric.diam R.escape = A.limitValue - A.boundedValue := by
  obtain ⟨hl,hu⟩ := A.escape_interval R h
  have hb := A.three_values.2
  apply le_antisymm
  · exact (Metric.diam_mono hu isCompact_Icc.isBounded).trans_eq (Real.diam_Icc hb)
  · exact (Real.diam_Ioo hb).symm.le.trans (Metric.diam_mono hl (isCompact_Icc.isBounded.subset hu))

theorem two_targets :
    A.boundedValue < A.limitValue ↔ ∃ u ∈ R.escape, ∃ v ∈ R.escape, u ≠ v := by
  obtain ⟨hl,hu⟩ := A.escape_interval R h
  constructor
  · intro ht
    obtain ⟨t,ht₁,ht₂⟩ := exists_between ht
    obtain ⟨s,hs₁,hs₂⟩ := exists_between ht₂
    exact ⟨t,hl ⟨ht₁,ht₂⟩,s,hl ⟨ht₁.trans hs₁,hs₂⟩,hs₁.ne⟩
  · rintro ⟨u,hu',v,hv',hne⟩
    obtain ⟨h₁,h₂⟩ := hu hu'
    obtain ⟨h₃,h₄⟩ := hu hv'
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact h₁.trans_lt (hlt.trans_le h₄)
    · exact h₃.trans_lt (hlt.trans_le h₂)

theorem uniform_iff :
    A.limitValue = A.boundedValue ↔
      ∀ t < A.limitValue, ∃ d : ℕ, ∀ z : ℝ, 0 < z →
        ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ z ∧ t ≤ R.score x := by
  constructor
  · intro he t ht
    exact A.uniform_witness R h (ht.trans_eq he)
  · intro hw
    refine le_antisymm ?_ A.three_values.2
    by_contra! hu
    obtain ⟨t,ht,hb⟩ := exists_between hu
    obtain ⟨d,hd⟩ := hw t hb
    obtain ⟨z,hz,hfail⟩ := ((A.escape_interval R h).1 (show t ∈
      Set.Ioo A.boundedValue A.limitValue from ⟨ht,hb⟩)).2 d
    obtain ⟨x,hc,he,hs⟩ := hd z hz
    exact (hfail x hc he).not_ge hs

end BoundaryDomains.Family
