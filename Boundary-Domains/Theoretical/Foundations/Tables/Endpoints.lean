import Theoretical.Foundations.Tables.Optimality

/-! # The order of limits and the three endpoints -/

noncomputable section
namespace BoundaryDomains

open scoped ENat
variable {V : Type*} [Fintype V] {E : V → V → Prop} {F H : Coeff}
  {z w τ : ℝ} {d : ℕ} {P : Table V d}

theorem spectrum_nonempty (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    (spectrum F E z).Nonempty := by
  obtain ⟨s, hs⟩ := scores_nonempty F E 1 hz
  exact ⟨s, 1, Nat.one_pos, hs⟩

theorem spectrum_bdd (F : Coeff) (E : V → V → Prop) (z : ℝ) :
    BddAbove (spectrum F E z) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨_, _, P, _, rfl⟩
  exact score_le P

theorem Fits.le_envelope (h : Fits F E z P) (hd : 0 < d) :
    score P ≤ envelope F E z :=
  le_csSup (spectrum_bdd F E z)
    (show score P ∈ spectrum F E z from ⟨d,hd,P,h,rfl⟩)

theorem envelope_le (hz : 0 ≤ z) (h : ∀ d, 0 < d → ∀ P : Table V d,
    Fits F E z P → score P ≤ τ) : envelope F E z ≤ τ := by
  refine csSup_le (spectrum_nonempty F E hz) ?_
  rintro _ ⟨d, hd, P, hp, rfl⟩
  exact h d hd P hp

theorem envelope_mono (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) (h : z ≤ w) :
    envelope F E z ≤ envelope F E w :=
  envelope_le hz fun _ hd _ hp => (hp.widen h).le_envelope hd

theorem strict_le_complex (F : Coeff) (E : V → V → Prop) :
    strict F E ≤ strict .complex E :=
  envelope_le le_rfl fun _ hd _ hp =>
    (hp.extend (H := .complex) (fun _ _ => trivial)).le_envelope hd

theorem soft_le_envelope (F : Coeff) (E : V → V → Prop) (hz : 0 < z) :
    soft F E ≤ envelope F E z := by
  apply csInf_le _ (show envelope F E z ∈ {a | ∃ w : ℝ, 0 < w ∧ envelope F E w = a}
    from ⟨z, hz, rfl⟩)
  refine ⟨strict F E, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact envelope_mono F E le_rfl hw.le

theorem le_soft (h : ∀ z, 0 < z → τ ≤ envelope F E z) : τ ≤ soft F E := by
  refine le_csInf ?_ ?_
  · exact ⟨_, 1, zero_lt_one, rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

theorem strict_le_soft (F : Coeff) (E : V → V → Prop) :
    strict F E ≤ soft F E :=
  le_soft fun _ hz => envelope_mono F E le_rfl hz.le

theorem three_domains (E : V → V → Prop) :
    strict .rational E ≤ strict .complex E ∧ strict .complex E ≤ soft .complex E :=
  ⟨strict_le_complex .rational E, strict_le_soft .complex E⟩

theorem separation (E : V → V → Prop) :
    soft .complex E - strict .rational E =
      (strict .complex E - strict .rational E) + (soft .complex E - strict .complex E) ∧
    0 ≤ strict .complex E - strict .rational E ∧
    0 ≤ soft .complex E - strict .complex E :=
  ⟨by ring, sub_nonneg.mpr (three_domains E).1, sub_nonneg.mpr (three_domains E).2⟩

theorem witness_below_envelope (hz : 0 ≤ z) (h : τ < envelope F E z) :
    ∃ d, Reaches F E z τ d := by
  obtain ⟨_, ⟨d, hd, P, hp, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (spectrum_nonempty F E hz) h
  exact ⟨d, hd, P, hp, ht.le⟩

theorem below_soft (hz : 0 < z) (h : τ < soft F E) : ∃ d, Reaches F E z τ d :=
  witness_below_envelope hz.le (h.trans_le (soft_le_envelope F E hz))

theorem above_soft (h : soft F E < τ) :
    ∃ z : ℝ, 0 < z ∧ ∀ w : ℝ, w ≤ z → cost F E w τ = ⊤ := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (show {a | ∃ w : ℝ, 0 < w ∧ envelope F E w = a}.Nonempty from
      ⟨_, 1, zero_lt_one, rfl⟩) h
  refine ⟨z,hz,fun w hw => cost_eq_top_iff.mpr ?_⟩
  rintro d ⟨hd, P, hp, ht⟩
  exact hlt.not_ge (ht.trans ((hp.widen hw).le_envelope hd))

/-- A finite-score query with a strict margin has a universal-existential form. -/
theorem soft_ge_iff : τ ≤ soft F E ↔
    ∀ z : ℝ, 0 < z → ∀ η : ℝ, 0 < η → ∃ d, Reaches F E z (τ - η) d := by
  constructor
  · exact fun h _ hz _ he => below_soft hz ((sub_lt_self _ he).trans_le h)
  · intro h
    apply le_soft
    intro z hz
    by_contra! hlt
    obtain ⟨_, hd, P, hp, ht⟩ := h z hz ((τ - envelope F E z) / 2) (by linarith)
    linarith [hp.le_envelope hd]

theorem strict_gt_iff : τ < strict F E ↔
    ∃ d : ℕ, 0 < d ∧ ∃ P : Table V d, Fits F E 0 P ∧ τ < score P := by
  constructor
  · intro h
    obtain ⟨_,⟨d,hd,P,hp,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
      (spectrum_nonempty F E (le_refl 0)) h
    exact ⟨d,hd,P,hp,ht⟩
  · rintro ⟨d,hd,P,hp,h⟩
    exact h.trans_le (hp.le_envelope hd)

/-- Both endpoints in the two positive-weight readings use one normalization. -/
theorem recover_endpoints {a A x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x^3 = a^2 * A) (h₂ : y^3 = a * A^2) :
    x^2 / y = a ∧ y^2 / x = A := by
  have c1 : (x^2)^3 = (a*y)^3 := by
    calc
      _ = (x^3)^2 := by ring
      _ = _ := by rw [h₁, mul_pow a y, h₂]; ring
  have c2 : (y^2)^3 = (A*x)^3 := by
    calc
      _ = (y^3)^2 := by ring
      _ = _ := by rw [h₂, mul_pow A x, h₁]; ring
  have odd3 : Odd 3 := by decide
  exact ⟨(div_eq_iff hy.ne').mpr (odd3.pow_injective c1),
         (div_eq_iff hx.ne').mpr (odd3.pow_injective c2)⟩

theorem interior_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x^2 / y - y^2 / x = (x-y) * (3 + (x-y)^2 / (x*y)) := by
  field_simp
  ring

end BoundaryDomains
