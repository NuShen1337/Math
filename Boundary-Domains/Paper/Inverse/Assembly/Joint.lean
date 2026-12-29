import Paper.Inverse.Assembly.Transfer

/-! # A finite, four-field form of the three-parameter construction -/

noncomputable section
namespace BoundaryDomains

variable {V W U Y : Type*} [Fintype V] [Fintype W] [Fintype U] [Fintype Y]
  {G : SimpleGraph V} {X : SimpleGraph Y} {H : SimpleGraph W} {K : SimpleGraph U}
  {z w a b t c B ρ : ℝ} {d m n l : ℕ}

theorem envelope_to_complex (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    envelope F E z ≤ envelope .complex E z :=
  envelope_le hz fun _ hd _ hp =>
    (hp.extend (H := .complex) (fun _ _ => trivial)).le_envelope hd

/-- The return window is B*z. The construction uses w < z. All upper
witnesses are actual complex tables. Only the neutral component needs
a lower certificate, and all three caps must hold at the return window. -/
theorem three_parameter_cost (F : Coeff)
    (f : WindowTransfer ((G ⊕g H) ⊕g K) X c B ρ)
    (hw : 0 ≤ w) (hwz : w < z) (hu : z ≤ ρ)
    (ha : envelope .complex G.Adj (B*z) ≤ a) (hb : envelope .complex H.Adj (B*z) ≤ b)
    (ht : envelope .complex K.Adj (B*z) ≤ t)
    (ga : Reaches .complex G.Adj w a d) (gb : Reaches .complex H.Adj w b m)
    (gc : Reaches .complex K.Adj w t n) (gl : Minimum .complex K.Adj (B*z) t l) :
    envelope F X.Adj z = a+b+t+c ∧
    ∃ D, Minimum F X.Adj z (a+b+t+c) D ∧ l ≤ D ∧ D ≤ 2*Nat.lcm (Nat.lcm d m) n ∧
      Real.log l ≤ Real.log D ∧
      Real.log D ≤ Real.log 2 + Real.log d + Real.log m + Real.log n := by
  have hz := hw.trans hwz.le
  have hz' := mul_nonneg f.factor.le hz
  have high := f.build hw (hwz.le.trans hu) (combine_lcm (combine_lcm ga gb) gc)
  obtain ⟨D,hd,hD⟩ := ((high.realify.rational_of_real hwz).of_rational F).exists_minimum
  have hcap : envelope .complex ((G ⊕g H) ⊕g K).Adj (B*z) ≤ a+b+t := by
    rw [envelope_sum _ _ _ hz',envelope_sum _ _ _ hz']
    exact add_le_add (add_le_add ha hb) ht
  have hlo : l ≤ D := by
    obtain ⟨hp,P,hP,hs⟩ := f.read hz hu hD.hit
    have h := (assemble_full_iff ha hb ht hz').mp
      ⟨hp,P,hP.extend (fun _ _ => trivial),hs⟩
    exact gl.lower _ h.2.2
  have hd' : D ≤ 2*Nat.lcm (Nat.lcm d m) n := by simpa only [two_mul] using hd
  have hd0 := hD.hit.1
  have hl0 := gl.hit.1
  have ha0 := ga.1
  have hb0 := gb.1
  have hc0 := gc.1
  refine ⟨le_antisymm ?_ ?_,D,hD,hlo,hd',Real.log_le_log (by positivity)
    (by exact_mod_cast hlo),?_⟩
  · exact (envelope_to_complex _ _ hz).trans
      (((f.sandwich .complex hz hu).2).trans (add_le_add hcap le_rfl))
  · obtain ⟨_,P,hp,hs⟩ := hD.hit
    exact hs.trans (hp.le_envelope hd0)
  · have hp : D ≤ 2*d*m*n := by
      rw [mul_assoc 2 d, mul_assoc 2 (d*m)]
      exact hd'.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by positivity)
        (Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _)
          (dvd_mul_left _ _)) _) (dvd_mul_left _ _))))
    rw [← Real.log_mul (by norm_num) (by positivity),
      ← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hp)

/-- A missing integer neutral score forces a whole rank unit of deficit
relative to each field's own strict endpoint, even when the other
two endpoints are irrational. -/
theorem strict_neutral_loss (F : Coeff) {q : ℕ}
    (f : WindowTransfer ((G ⊕g H) ⊕g K) X c B ρ)
    (hn : strict F K.Adj = q) (hd : 0 < d)
    (hm : ¬ Reaches F K.Adj 0 q d) :
    optimum F X.Adj d 0 ≤ strict F X.Adj - 1 / d := by
  have hp : 0 < (d:ℝ) := by positivity
  have hK : optimum F K.Adj d 0 ≤ (q:ℝ) - 1 / d := by
    obtain ⟨P,hP,he⟩ := optimum_attained F K.Adj d (le_refl (0:ℝ))
    have hl : score P < q := lt_of_not_ge fun h => hm ⟨hd,P,hP,h⟩
    have hr : totalRank P < q*d := by exact_mod_cast (div_lt_iff₀ hp).mp hl
    rw [← he,score,le_sub_iff_add_le,← add_div,div_le_iff₀ hp]
    exact_mod_cast Nat.succ_le_of_lt hr
  have hG : optimum F G.Adj d 0 ≤ strict F G.Adj := by
    obtain ⟨P,hP,he⟩ := optimum_attained F G.Adj d (le_refl (0:ℝ))
    exact he ▸ hP.le_envelope hd
  have hH : optimum F H.Adj d 0 ≤ strict F H.Adj := by
    obtain ⟨P,hP,he⟩ := optimum_attained F H.Adj d (le_refl (0:ℝ))
    exact he ▸ hP.le_envelope hd
  obtain ⟨P,hP,he⟩ := optimum_attained F X.Adj d (le_refl (0:ℝ))
  have h := f.read le_rfl f.radius.le
    (show Reaches F X.Adj 0 ((score P-c)+c) d from ⟨hd,P,hP,by simp⟩)
  rw [mul_zero,reaches_iff hd le_rfl,optimum_sum _ _ _ hd le_rfl,
    optimum_sum _ _ _ hd le_rfl,he] at h
  rw [f.strict_eq,strict_sum,strict_sum,hn]
  linarith

end BoundaryDomains
