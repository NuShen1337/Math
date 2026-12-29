import Paper.Inverse.Assembly.Joint

/-! # Attainment and least order after a change of window -/

noncomputable section
namespace BoundaryDomains

variable {V W U Y : Type*} [Fintype V] [Fintype W] [Fintype U] [Fintype Y]
  {G : SimpleGraph V} {X : SimpleGraph Y} {H : SimpleGraph W} {K : SimpleGraph U}
  {z w a b t c B ρ : ℝ} {d m n l : ℕ}

/-- At a fixed order the two threshold implications have exactly the
content of the two inequalities. Neither direction changes the order. -/
theorem windowTransfer_iff_optima :
    WindowTransfer G X c B ρ ↔ 0 < B ∧ 0 < ρ ∧
    ∀ (F : Coeff) (d : ℕ), 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ ρ →
      optimum F G.Adj d z + c ≤ optimum F X.Adj d z ∧
      optimum F X.Adj d z ≤ optimum F G.Adj d (B*z) + c := by
  constructor
  · intro f
    refine ⟨f.factor, f.radius, fun F d hd z hz hu => ?_⟩
    have hs := mul_nonneg f.factor.le hz
    constructor
    · exact (reaches_iff hd hz).mp (f.build hz hu ((reaches_iff hd hz).mpr le_rfl))
    · apply sub_le_iff_le_add.mp
      exact (reaches_iff hd hs).mp (f.read hz hu ((reaches_iff hd hz).mpr
        (by rw [sub_add_cancel])))
  · rintro ⟨hB, hρ, s⟩
    refine ⟨hB, hρ, ?_, ?_⟩
    · intro F d z τ hz hu h
      exact (reaches_iff h.1 hz).mpr ((add_le_add_left ((reaches_iff h.1 hz).mp h) c).trans
        (s F d h.1 z hz hu).1)
    · intro F d z τ hz hu h
      apply (reaches_iff h.1 (mul_nonneg hB.le hz)).mpr
      exact le_of_add_le_add_right (((reaches_iff h.1 hz).mp h).trans (s F d h.1 z hz hu).2)

/-- The least threshold witness attains the global maximum. Every other
maximizing order is at least as large. -/
theorem Minimum.maximizing_order {F : Coeff} {E : V → V → Prop}
    (h : Minimum F E z a d) (hz : 0 ≤ z) (cap : envelope F E z ≤ a) :
    IsGreatest {q : ℝ | ∃ m : ℕ, 0 < m ∧ optimum F E m z = q} a ∧
    IsLeast {m : ℕ | 0 < m ∧ optimum F E m z = a} d := by
  have upper : ∀ m : ℕ, 0 < m → optimum F E m z ≤ a := by
    intro m hm
    obtain ⟨P, hp, he⟩ := optimum_attained F E m hz
    exact he ▸ (hp.le_envelope hm).trans cap
  have he := (upper d h.hit.1).antisymm ((reaches_iff h.hit.1 hz).mp h.hit)
  refine ⟨⟨⟨d, h.hit.1, he⟩, ?_⟩, ⟨⟨h.hit.1, he⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact upper m hm
  · rintro m ⟨hm, eq⟩
    exact h.lower m ((reaches_iff hm hz).mpr eq.ge)

/-- In II 2.3 the order bounded by the two construction costs is the
first order where the displayed maximum is attained, in each field. -/
theorem three_parameter_maximum (F : Coeff)
    (f : WindowTransfer ((G ⊕g H) ⊕g K) X c B ρ)
    (hw : 0 ≤ w) (hwz : w < z) (hu : z ≤ ρ)
    (ha : envelope .complex G.Adj (B*z) ≤ a) (hb : envelope .complex H.Adj (B*z) ≤ b)
    (ht : envelope .complex K.Adj (B*z) ≤ t)
    (ga : Reaches .complex G.Adj w a d) (gb : Reaches .complex H.Adj w b m)
    (gc : Reaches .complex K.Adj w t n) (gl : Minimum .complex K.Adj (B*z) t l) :
    ∃ D, Minimum F X.Adj z (a+b+t+c) D ∧
      IsGreatest {q : ℝ | ∃ j : ℕ, 0 < j ∧ optimum F X.Adj j z = q} (a+b+t+c) ∧
      IsLeast {j : ℕ | 0 < j ∧ optimum F X.Adj j z = a+b+t+c} D ∧
      l ≤ D ∧ D ≤ 2*Nat.lcm (Nat.lcm d m) n := by
  obtain ⟨cap, D, hD, lower, upper, _⟩ := three_parameter_cost F f hw hwz hu ha hb ht ga gb gc gl
  obtain ⟨greatest, least⟩ := hD.maximizing_order (hw.trans hwz.le) cap.le
  exact ⟨D, hD, greatest, least, lower, upper⟩

end BoundaryDomains
