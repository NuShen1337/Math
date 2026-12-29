import Theoretical.Foundations.Coefficients.Density

/-! # A single rational experiment with three readings -/

noncomputable section
namespace BoundaryDomains

open scoped ENat
variable {V : Type*} [Fintype V] {E : V → V → Prop} {τ z : ℝ} {d : ℕ}

theorem rational_after_doubling (h : Reaches .complex E 0 τ d) (hz : 0 < z) :
    Reaches .rational E z τ (d+d) := h.realify.rational_of_real hz

/-- With the order fixed, the right limit over rational tables gives the real
optimum in that very order. Realification is only used across orders. -/
theorem rational_fixed_limit (E : V → V → Prop) (hd : 0 < d) :
    sInf {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s} =
      optimum .real E d 0 := by
  let S := {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s}
  have low : ∀ s ∈ S, optimum .real E d 0 ≤ s := by
    rintro _ ⟨z,hz,rfl⟩
    have h : Reaches .real E 0 (optimum .real E d 0) d := (reaches_iff hd le_rfl).mpr le_rfl
    exact (reaches_iff hd hz.le).mp (h.rational_of_real hz)
  refine le_antisymm ((reaches_iff hd le_rfl).mp (rational_closure ?_))
    (le_csInf (show S.Nonempty from ⟨_,1,zero_lt_one,rfl⟩) low)
  intro z hz
  exact (reaches_iff hd hz.le).mpr (csInf_le ⟨_,low⟩ (show _ ∈ S from ⟨z,hz,rfl⟩))

theorem rational_iterated_limit (E : V → V → Prop) :
    sSup {a | ∃ d : ℕ, 0 < d ∧
      sInf {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s} = a} = strict .complex E := by
  let T := {a | ∃ d : ℕ, 0 < d ∧ sInf {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s} = a}
  have mem (d : ℕ) (hd : 0 < d) : optimum .real E d 0 ∈ T :=
    ⟨d,hd,rational_fixed_limit E hd⟩
  have up : ∀ a ∈ T, a ≤ envelope .real E 0 := by
    rintro _ ⟨d,hd,rfl⟩
    obtain ⟨P,hp,he⟩ := optimum_attained .real E d (le_refl (0:ℝ))
    rw [rational_fixed_limit E hd,← he]
    exact hp.le_envelope hd
  rw [strict,← real_eq_complex _ le_rfl]
  refine le_antisymm (csSup_le ⟨_,mem 1 one_pos⟩ up) ?_
  exact envelope_le le_rfl fun d hd _ hp =>
    hp.le_optimum.trans (le_csSup (show BddAbove T from ⟨_,up⟩) (mem d hd))

/-- The middle endpoint can be read using rational tables alone. A single
dimension is chosen before all the positive tolerances are tested. -/
theorem rational_middle (E : V → V → Prop) :
    sSup {s | ∃ d, ∀ z : ℝ, 0 < z → Reaches .rational E z s d} = strict .complex E := by
  let T := {s | ∃ d, ∀ z : ℝ, 0 < z → Reaches .rational E z s d}
  have low : T.Nonempty :=
    ⟨0,1,fun z hz => ⟨Nat.one_pos,_,fits_zero _ _ 1 hz.le,score_nonneg _⟩⟩
  have up : ∀ t ∈ T, t ≤ strict .complex E := by
    rintro t ⟨d,ht⟩
    obtain ⟨hd,P,hp,hs⟩ := close_fixed_order ht
    exact hs.trans (hp.le_envelope hd)
  refine le_antisymm (csSup_le low up) ?_
  refine envelope_le le_rfl fun d hd P hp => ?_
  have h : Reaches .complex E 0 (score P) d := ⟨hd,P,hp,le_rfl⟩
  exact le_csSup (show BddAbove T from ⟨_,up⟩) ⟨d+d,fun _ => rational_after_doubling h⟩

/-- The upper endpoint exchanges the two quantifiers. The margin in the
score is essential when the all-order supremum is unattained. -/
theorem rational_soft_iff : τ ≤ soft .complex E ↔ ∀ z : ℝ, 0 < z →
    ∀ η : ℝ, 0 < η → ∃ d, Reaches .rational E z (τ-η) d := by
  rw [← soft_invariant .rational E, soft_ge_iff]

/-- Below the middle endpoint there is a fixed rational budget at every
positive tolerance, even if the exact rational threshold fails. -/
theorem bounded_below_middle (h : τ < strict .complex E) :
    ∃ b : ℕ, ∀ z : ℝ, 0 < z → cost .rational E z τ ≤ b := by
  obtain ⟨d, hd, P, hp, ht⟩ := strict_gt_iff.mp h
  have hr : Reaches .complex E 0 τ d := ⟨hd,P,hp,ht.le⟩
  exact ⟨d+d,fun _ hz => (rational_after_doubling hr hz).cost_le⟩

theorem arithmetic_interval (h₁ : strict .rational E < τ) (h₂ : τ < strict .complex E) :
    cost .rational E 0 τ = ⊤ ∧ ∃ b : ℕ, ∀ z : ℝ, 0 < z → cost .rational E z τ ≤ b := by
  refine ⟨cost_eq_top_iff.mpr ?_, bounded_below_middle h₂⟩
  rintro d ⟨hd,P,hp,ht⟩
  exact h₁.not_ge (ht.trans (hp.le_envelope hd))

theorem limit_interval (F : Coeff) (h₁ : strict .complex E < τ) (h₂ : τ < soft .complex E)
    (b : ℕ) : ∃ z : ℝ, 0 < z ∧ ∀ w : ℝ, 0 < w → w ≤ z →
      (b : ℕ∞) < cost F E w τ ∧ cost F E w τ < ⊤ := by
  obtain ⟨z,hz,esc⟩ := escape_budget F h₁ b
  refine ⟨z,hz,fun w hw hwz => ⟨esc w hwz, ?_⟩⟩
  have h : τ < soft F E := (soft_invariant F E).symm ▸ h₂
  obtain ⟨d,hd⟩ := below_soft hw h
  exact lt_of_le_of_lt hd.cost_le (by simp)

/-- A simple cost comparison that uses the same target in both models. -/
theorem complex_budget_real (h : cost .complex E z τ ≤ d) :
    cost .real E z τ ≤ (↑(d+d) : ℕ∞) := by
  obtain ⟨m,hm,hr⟩ := cost_le_iff.mp h
  exact cost_le_iff.mpr ⟨m+m,by omega,hr.realify⟩

end BoundaryDomains
