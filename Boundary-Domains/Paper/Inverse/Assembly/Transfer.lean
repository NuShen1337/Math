import Paper.Inverse.Assembly.Assembly
import Paper.Inverse.Assembly.Star
import Paper.Foundations.Resources.Experiment

/-! # Exact order transport with a rescaled return window -/

noncomputable section
namespace BoundaryDomains

variable {V W U Y : Type*} [Fintype V] [Fintype W] [Fintype U] [Fintype Y]
  {G : SimpleGraph V} {X : SimpleGraph Y} {H : SimpleGraph W} {K : SimpleGraph U}
  {F : Coeff} {z w τ c B ρ : ℝ} {d : ℕ}

theorem star_transfer (G : SimpleGraph V) (v : V) {k : ℕ} (hk : 0 < k) :
    WindowTransfer G (attachStar G v k) k 1 (1/2) where
  factor := one_pos
  radius := by norm_num
  build hz hu := (star_reaches _ G v hk hz (by linarith) _ _).mpr
  read hz hu h := by
    rw [one_mul]
    exact (star_reaches _ G v hk hz (by linarith) _ _).mp h

theorem WindowTransfer.sandwich (h : WindowTransfer G X c B ρ) (F : Coeff)
    (hz : 0 ≤ z) (hu : z ≤ ρ) :
    envelope F G.Adj z + c ≤ envelope F X.Adj z ∧
    envelope F X.Adj z ≤ envelope F G.Adj (B*z) + c := by
  constructor
  · apply le_sub_iff_add_le.mp
    refine envelope_le hz fun d hd P hp => ?_
    obtain ⟨_,Q,hq,hq'⟩ := h.build hz hu
      (show Reaches F G.Adj z (score P) d from ⟨hd,P,hp,le_rfl⟩)
    exact le_sub_iff_add_le.mpr (hq'.trans (hq.le_envelope hd))
  · refine envelope_le hz fun d hd P hp => ?_
    obtain ⟨_,Q,hq,hq'⟩ := h.read hz hu
      (show Reaches F X.Adj z ((score P - c) + c) d from ⟨hd,P,hp,by simp⟩)
    exact sub_le_iff_le_add.mp (hq'.trans (hq.le_envelope hd))

theorem WindowTransfer.strict_eq (h : WindowTransfer G X c B ρ) (F : Coeff) :
    strict F X.Adj = strict F G.Adj + c := by
  obtain ⟨hl,hu⟩ := h.sandwich F le_rfl h.radius.le
  rw [mul_zero] at hu
  exact le_antisymm hu hl

theorem WindowTransfer.soft_eq (h : WindowTransfer G X c B ρ) (F : Coeff) :
    soft F X.Adj = soft F G.Adj + c := by
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    refine le_soft fun w hw => sub_le_iff_le_add.mpr ?_
    have he := h.factor
    have hz := lt_min h.radius (div_pos hw he)
    refine (soft_le_envelope F X.Adj hz).trans (((h.sandwich F hz.le (min_le_left _ _)).2).trans
      (add_le_add (envelope_mono _ _ (mul_pos he hz).le ?_) le_rfl))
    rw [mul_comm]
    exact (le_div_iff₀ he).mp (min_le_right _ _)
  · refine le_soft fun w hw => ?_
    have hz := lt_min h.radius hw
    exact (add_le_add (soft_le_envelope F G.Adj hz) le_rfl).trans
      ((h.sandwich F hz.le (min_le_left _ _)).1.trans
        (envelope_mono _ _ hz.le (min_le_right _ _)))

theorem WindowTransfer.readings (h : WindowTransfer G X c B ρ) {x y a : ℝ}
    (g : Readings G x y a) : Readings X (x+c) (y+c) (a+c) :=
  ⟨by rw [h.strict_eq,g.arithmetic],by rw [h.strict_eq,g.analytic],
    by rw [h.soft_eq,g.limiting]⟩

theorem Reaches.of_rational (h : Reaches .rational G.Adj z τ d) (F : Coeff) :
    Reaches F G.Adj z τ d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  refine ⟨hd,P,hp.extend ?_,hs⟩
  rintro _ ⟨q,rfl⟩
  cases F with
  | rational => exact ⟨q,rfl⟩
  | gaussian => exact ⟨q,0,by simp⟩
  | real => simp [Coeff.admits]
  | complex => trivial

/-- A complex witness at a tighter window works at twice the order in
every field, whereas the converse keeps the order but loses a factor B
in the window. -/
theorem WindowTransfer.minimum (h : WindowTransfer G X c B ρ) (F : Coeff)
    (hw : 0 ≤ w) (hwz : w < z) (hu : z ≤ ρ) {m : ℕ}
    (low : Minimum .complex G.Adj (B*z) τ m)
    (high : Reaches .complex G.Adj w τ d) :
    ∃ D, Minimum F X.Adj z (τ+c) D ∧ m ≤ D ∧ D ≤ d+d := by
  have ht := h.build hw (hwz.le.trans hu) high
  have ha := (ht.realify.rational_of_real hwz).of_rational F
  obtain ⟨D,hd,hD⟩ := ha.exists_minimum
  obtain ⟨hn,Q,hq,hs⟩ := h.read (hw.trans hwz.le) hu hD.hit
  exact ⟨D,hD,low.lower D ⟨hn,Q,hq.extend (fun _ _ => trivial),hs⟩,hd⟩

/-- Transfer the three readings through the final graph conversion. -/
theorem three_parameter_readings {a b t u v : ℝ}
    (g : Readings G (a-u) a a) (h : Readings H (b-v) (b-v) b)
    (n : Readings K t t t) (f : WindowTransfer ((G ⊕g H) ⊕g K) X c B ρ) :
    Readings X (a+b+t+c-u-v) (a+b+t+c-v) (a+b+t+c) := by
  have hl := f.readings (assemble_readings g h n)
  rwa [show a+b+t+c-u-v = a+b+t-u-v+c by ring,show a+b+t+c-v = a+b+t-v+c by ring]

end BoundaryDomains
