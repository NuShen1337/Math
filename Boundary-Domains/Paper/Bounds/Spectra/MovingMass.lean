import Paper.Bounds.Spectra.FixedMass

/-! # A rational window suffices for every field in the moving limit -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

variable [Fintype V] [Nonempty V]

theorem cut_mass (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (ht : 0 ≤ t) (ht' : t < 1) :
    upper (mass t) (spectraOf F E) ≤ 1-1/envelope .complex E (t/(1-t)) := by
  have hw := div_nonneg ht (sub_pos.mpr ht').le
  have hp := (strict_pos .complex hL).trans_le (envelope_mono .complex E le_rfl hw)
  apply sup_mass_le (nonempty F hs hL)
  intro g
  obtain ⟨P,hp',_,he⟩ := cut_table g ht ht'
  exact (score_conversion g ht' hp).mpr
    (he.symm.trans_le (hp'.le_envelope (above_pos g ht')))

theorem rational_window (F : Coeff) {Δ : ℕ} (hΔ : 0 < Δ) (ht : 0 < t) :
    ∃ w : ℝ, 0 < w ∧ F.admits (((Δ:ℝ)*w:ℝ):ℂ) ∧
      (1+Δ*w)⁻¹ * (2*Δ*w) ≤ t := by
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn (show 0 < t/(2*Δ) by positivity)
  refine ⟨q,hq,?_,?_⟩
  · exact_mod_cast F.rational_scalar ((Δ:ℚ)*q)
  · have hi : 1 ≤ 1+(Δ:ℝ)*q := le_add_of_nonneg_right (by positivity)
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hi)).trans
      (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp hu |>.le)

theorem window_mass (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v)
    (ht : 0 < t) (ht' : t < 1) :
    1-1/soft .complex E ≤ upper (mass t) (spectraOf F E) := by
  have hw := div_nonneg ht.le (sub_pos.mpr ht').le
  have hp := (strict_pos .complex hL).trans_le (envelope_mono .complex E le_rfl hw)
  have hu := (recover_bound hp (cut_mass F hs hL ht.le ht')).1
  have ha := (strict_pos .complex hL).trans_le (strict_le_soft .complex E)
  rw [sub_le_comm,← le_one_div ha (sub_pos.mpr hu),← soft_invariant F]
  obtain ⟨w,hw,hf,he⟩ := rational_window F (Δ := Fintype.card V) Fintype.card_pos ht
  refine (soft_le_envelope F E hw).trans (envelope_le hw.le ?_)
  intro d hd P hP
  obtain ⟨Q,hq,he',hpos⟩ := positive_optimizer F hL hd hw.le
  obtain ⟨g,_,hg⟩ := input_witness hs hL (degree_upper E) hw.le hf hq hpos he ht'
  rw [← inverse_fraction] at hg
  exact (hP.le_optimum.trans_eq he'.symm).trans (hg.trans
    (one_div_le_one_div_of_le (sub_pos.mpr hu) (sub_le_sub_left (le_mass_sup g t) _)))

theorem all_orders (F : Coeff) (hs : ∀ u v, E u v → E v u) (hL : ∀ v, ¬E v v) :
    sInf ((fun t => upper (mass t) (spectraOf F E)) '' Set.Ioi 0) =
      1-1/soft .complex E := by
  let M := fun t => upper (mass t) (spectraOf F E)
  have hn := nonempty F hs hL
  have he := mass_mono hn
  have ha := (strict_pos .complex hL).trans_le (strict_le_soft .complex E)
  have hu (w : ℝ) (hw : 0 < w) :
      sInf (M '' Set.Ioi 0) ≤ 1-1/envelope .complex E w := by
    have ht := div_pos hw (show 0 < 1+w by positivity)
    have ht' : w/(1+w) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hc := cut_mass F hs hL ht.le ht'
    rw [show w/(1+w)/(1-w/(1+w)) = w by field_simp; ring] at hc
    exact (csInf_le (he.map_bddBelow bddBelow_Ioi) ⟨_,ht,rfl⟩).trans hc
  refine le_antisymm ?_ (le_csInf (Set.nonempty_Ioi.image M) ?_)
  · have hl := (recover_bound (ha.trans_le (soft_le_envelope .complex E zero_lt_one))
      (hu 1 zero_lt_one)).1
    change sInf (M '' Set.Ioi 0) ≤ _
    rw [le_sub_comm,one_div_le ha (sub_pos.mpr hl)]
    exact le_soft fun w hw => (recover_bound
      (ha.trans_le (soft_le_envelope .complex E hw)) (hu w hw)).2
  · rintro _ ⟨t,ht,rfl⟩
    have he' : 0 < min t (1/2) := lt_min ht (by norm_num)
    exact (window_mass F hs hL he' (by exact (min_le_right _ _).trans_lt (by norm_num))).trans
      (he (min_le_left _ _))

end BoundaryDomains.Bounds.Spectral
