import Paper.Foundations.Quantifiers.TargetInterval

/-! # When attainment includes precisely the upper endpoint among the escaping targets -/

noncomputable section
namespace BoundaryDomains.Pricing

open Filter Topology
open scoped Classical ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}

theorem plateau_targets {w : ℝ} {d : ℕ} (hw : 0 < w)
    (hl : Reaches .real E 0 (strict .complex E) d)
    (hu : ∀ F, ∀ z : ℝ, 0 < z → z ≤ w →
      IsGreatest (spectrum F E z) (soft .complex E)) (F : Coeff) :
    {t | Escapes F E t} = Set.Ioc (strict .complex E) (soft .complex E) := by
  ext t
  constructor
  · intro h
    change Escapes F E t at h
    refine ⟨lt_of_not_ge ?_,((escape_scores F E).2 h).2⟩
    intro ht
    obtain ⟨z,hz,hb⟩ := h.unbounded d
    exact hb.not_ge (((hl.rational_of_real hz).enlarge_rational F).relax le_rfl ht).cost_le
  · rintro ⟨ha,hb⟩
    refine ⟨fun z hz => ?_,cost_tendsto_top ha F⟩
    obtain ⟨m,hm,P,hP,hs⟩ := (hu F _ (lt_min hz hw) (min_le_right _ _)).1
    have h : Reaches F E z t m :=
      ⟨hm,P,hP.widen (min_le_left _ _),hb.trans_eq hs.symm⟩
    exact h.cost_le.trans_lt (ENat.natCast_lt_top _)

end BoundaryDomains.Pricing
