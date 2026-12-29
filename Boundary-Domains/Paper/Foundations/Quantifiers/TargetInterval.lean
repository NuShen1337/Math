import Theoretical.Foundations.Quantifiers.CostConvergence
import Paper.Foundations.Quantifiers.ResourceLaw
import Paper.Foundations.Quantifiers.PointCosts
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # A field-by-field description of the targets with diverging cost -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem escape_endpoints (E : V → V → Prop) (τ : ℝ) :
    (Escapes .rational E τ ↔ (∀ z : ℝ, 0 < z → cost .rational E z τ < ⊤) ∧
      cost .real E 0 τ = ⊤) ∧
    (Escapes .gaussian E τ ↔ (∀ z : ℝ, 0 < z → cost .gaussian E z τ < ⊤) ∧
      cost .complex E 0 τ = ⊤) ∧
    (Escapes .real E τ ↔ (∀ z : ℝ, 0 < z → cost .real E z τ < ⊤) ∧
      cost .real E 0 τ = ⊤) ∧
    (Escapes .complex E τ ↔ (∀ z : ℝ, 0 < z → cost .complex E z τ < ⊤) ∧
      cost .complex E 0 τ = ⊤) := by
  obtain ⟨hc,hq,hg,hr⟩ := point_costs E τ
  simp only [escape_iff_positive_cost,hc,hq,hg,hr,iff_self,and_self]

theorem escape_scores (F : Coeff) (E : V → V → Prop) :
    Set.Ioo (strict .complex E) (soft .complex E) ⊆ {t | Escapes F E t} ∧
    {t | Escapes F E t} ⊆ Set.Icc (strict .complex E) (soft .complex E) := by
  constructor
  · rintro t ⟨ht,hs⟩
    obtain ⟨hf,he,_⟩ := (two_intervals E t).2.1 ht hs
    exact ⟨hf F,he F⟩
  · intro t h
    change Escapes F E t at h
    constructor
    · by_contra! ht
      obtain ⟨b,_,hb⟩ := uniform_below_middle ht
      obtain ⟨z,hz,hl⟩ := h.unbounded b
      exact hl.not_ge (hb F z hz)
    · by_contra! ht
      obtain ⟨z,hz,hf⟩ := uniform_above_soft ht
      exact (h.1 z hz).ne (hf F z le_rfl)

theorem escape_width (F : Coeff) (E : V → V → Prop) :
    Metric.diam {t | Escapes F E t} = soft .complex E - strict .complex E := by
  obtain ⟨hl,hu⟩ := escape_scores F E
  have hb := strict_le_soft .complex E
  apply le_antisymm
  · exact (Metric.diam_mono hu isCompact_Icc.isBounded).trans_eq (Real.diam_Icc hb)
  · exact (Real.diam_Ioo hb).symm.le.trans (Metric.diam_mono hl (isCompact_Icc.isBounded.subset hu))

theorem distinct_escape_scores (F : Coeff) (E : V → V → Prop) :
    0 < soft .complex E - strict .complex E ↔
      ∃ u v : ℝ, Escapes F E u ∧ Escapes F E v ∧ u ≠ v := by
  obtain ⟨hl,hu⟩ := escape_scores F E
  rw [sub_pos]
  constructor
  · intro hm
    obtain ⟨u,h1,h2⟩ := exists_between hm
    obtain ⟨v,h3,h4⟩ := exists_between h2
    exact ⟨u,v,hl ⟨h1,h2⟩,hl ⟨h1.trans h3,h4⟩,h3.ne⟩
  · rintro ⟨u,v,h₁,h₂,hn⟩
    obtain ⟨ha,hb⟩ := hu h₁
    obtain ⟨hc,hd⟩ := hu h₂
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ha.trans_lt (hlt.trans_le hd)
    · exact hc.trans_lt (hlt.trans_le hb)

theorem upper_endpoint_not_escaping (hz : 0 < z)
    (hm : ∀ d, ¬ Reaches F E z (soft .complex E) d) :
    ¬ Escapes F E (soft .complex E) := by
  exact fun h => (h.1 z hz).ne (cost_eq_top_iff.mpr hm)

end BoundaryDomains
