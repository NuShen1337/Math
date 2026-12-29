import Theoretical.Foundations.Tables.DirectSum
import Paper.Foundations.Resources.Queries
import Mathlib.Analysis.Subadditive

/-! # Convergence in the dimension and uniform stability

Taking a cap allows the optimum to be achieved at a smaller dimension.
The gain of the capped optimum is squeezed between the limiting gap
and the gain at a single common dimension.
-/

noncomputable section
namespace BoundaryDomains

open Filter Topology
variable {V : Type*} [Fintype V] {E : V → V → Prop} {F : Coeff}
  {z w t : ℝ} {d D : ℕ}

/-- Fekete's lemma for total rank at a fixed window, for every field. -/
theorem optimum_tendsto (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    Tendsto (fun d => optimum F E d z) atTop (𝓝 (envelope F E z)) := by
  have hs : Subadditive (fun d => -(peakRank F E z d : ℝ)) := by
    intro d n
    have h : (peakRank F E z d:ℝ) + peakRank F E z n ≤ peakRank F E z (d+n) := by
      exact_mod_cast peakRank_superadditive F E hz d n
    simpa only [neg_add_rev, add_comm] using neg_le_neg h
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨_,⟨n,hn,P,hp,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (spectrum_nonempty F E hz) ha
    have he := ht.trans_le hp.le_optimum
    rw [optimum_eq_peakRank _ _ _ hz] at he
    have ha' : -(peakRank F E z n:ℝ) / n < -a := by rwa [neg_div,neg_lt_neg_iff]
    filter_upwards [hs.eventually_div_lt_of_div_lt hn.ne' ha'] with d hd
    rwa [optimum_eq_peakRank _ _ _ hz,← neg_lt_neg_iff,← neg_div]
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact (optimum_le_envelope F E hd hz).trans_lt ha

theorem capped_le (hD : 0 < D) (h : ∀ d, 0 < d → d ≤ D → optimum F E d z ≤ t) :
    capped F E D z ≤ t := by
  refine csSup_le ⟨_,D,hD,le_rfl,rfl⟩ ?_
  rintro _ ⟨d,hd,hb,rfl⟩
  exact h d hd hb

theorem optimum_le_capped (F : Coeff) (E : V → V → Prop)
    (hz : 0 ≤ z) (hd : 0 < d) (hb : d ≤ D) : optimum F E d z ≤ capped F E D z := by
  refine le_csSup ⟨envelope F E z,?_⟩ ⟨d,hd,hb,rfl⟩
  rintro _ ⟨n,hn,_,rfl⟩
  exact optimum_le_envelope _ _ hn hz

theorem capped_le_envelope (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) (hD : 0 < D) :
    capped F E D z ≤ envelope F E z := by
  exact capped_le hD fun _ hd _ => optimum_le_envelope F E hd hz

theorem capped_tendsto (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    Tendsto (fun D => capped F E D z) atTop (𝓝 (envelope F E z)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (optimum_tendsto F E hz) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with D hD
    exact optimum_le_capped F E hz hD le_rfl
  · filter_upwards [eventually_gt_atTop 0] with D hD
    exact capped_le_envelope F E hz hD

/-- Simultaneous control at every positive dimension up to the given cap. -/
theorem bounded_window (E : V → V → Prop) (D : ℕ) (ht : 0 < t) :
    ∃ w : ℝ, 0 < w ∧ ∀ z, 0 ≤ z → z ≤ w → ∀ d, 0 < d → d ≤ D →
      optimum .complex E d z - optimum .complex E d 0 ≤ t := by
  induction D with
  | zero => exact ⟨1,zero_lt_one,fun _ _ _ _ hd hb => (hd.not_ge hb).elim⟩
  | succ D ih =>
    obtain ⟨w,hw,hw'⟩ := ih
    have h := (fixed_order_limit E (Nat.succ_pos D)).trans_lt
      (lt_add_of_pos_right (optimum .complex E (D+1) 0) ht)
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := exists_lt_of_csInf_lt
      (show {a | ∃ z : ℝ, 0 < z ∧ optimum .complex E (D+1) z = a}.Nonempty from
        ⟨_,1,zero_lt_one,rfl⟩) h
    refine ⟨min w y,lt_min hw hy,?_⟩
    intro z hz hb d hd hd'
    rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
    · have h₁ := optimum_mono .complex E (D+1) hz (hb.trans (min_le_right _ _))
      linarith
    · exact hw' z hz (hb.trans (min_le_left _ _)) d hd (Nat.le_of_lt_succ hlt)

/-- Above the limiting gap, one positive window works in all dimensions. -/
theorem uniform_window (E : V → V → Prop) (ht : soft .complex E - strict .complex E < t) :
    ∃ w : ℝ, 0 < w ∧ ∀ z, 0 ≤ z → z ≤ w → ∀ d, 0 < d →
      optimum .complex E d z - optimum .complex E d 0 ≤ t := by
  have ht' := (sub_nonneg.mpr (strict_le_soft .complex E)).trans_lt ht
  obtain ⟨x,hx,hx'⟩ := exists_between (show soft .complex E < strict .complex E + t by linarith)
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (show {a | ∃ z : ℝ, 0 < z ∧ envelope .complex E z = a}.Nonempty from
      ⟨_,1,zero_lt_one,rfl⟩) hx
  have hlow : x-t < envelope .complex E 0 := by
    change x-t < strict .complex E
    linarith
  obtain ⟨D,hD⟩ := eventually_atTop.1
    ((optimum_tendsto .complex E (show (0:ℝ) ≤ 0 from le_rfl)).eventually (lt_mem_nhds hlow))
  obtain ⟨v,hv,hv'⟩ := bounded_window E D ht'
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro z hz hb d hd
  by_cases hs : d ≤ D
  · exact hv' z hz (hb.trans (min_le_right _ _)) d hd hs
  have h₁ := (optimum_le_envelope .complex E hd hz).trans
    (envelope_mono .complex E hz (hb.trans (min_le_left _ _)))
  have h₂ : x-t < optimum .complex E d 0 := hD d (le_of_not_ge hs)
  linarith

theorem windowGain_le {S : ℕ → ℝ → ℝ}
    (h : ∀ d, 0 < d → S d z - S d 0 ≤ t) : windowGain S z ≤ t := by
  refine csSup_le ⟨_,1,Nat.one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact h d hd

theorem le_windowGain {S : ℕ → ℝ → ℝ} (hd : 0 < d)
    (h : ∀ n, 0 < n → S n z - S n 0 ≤ t) : S d z - S d 0 ≤ windowGain S z := by
  refine le_csSup ⟨t,?_⟩ ⟨d,hd,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  exact h n hn

theorem fixed_gain_le (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) (hd : 0 < d) :
    optimum F E d z - optimum F E d 0 ≤ windowGain (optimum F E) z := by
  apply le_windowGain (t := envelope F E z) hd
  intro n hn
  have hn' := (score_nonneg _).trans ((fits_zero F E n (show (0:ℝ) ≤ 0 from le_rfl)).le_optimum)
  exact (sub_le_self _ hn').trans (optimum_le_envelope F E hn hz)

theorem cap_gain_le_fixed (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    windowGain (capped F E) z ≤ windowGain (optimum F E) z := by
  apply windowGain_le
  intro D hD
  rw [sub_le_iff_le_add]
  apply capped_le hD
  intro d hd hb
  have h₁ := fixed_gain_le F E hz hd
  have h₂ := optimum_le_capped F E (show (0:ℝ) ≤ 0 from le_rfl) hd hb
  linarith

theorem gap_le_cap_gain (F : Coeff) (E : V → V → Prop) (hz : 0 < z) :
    soft F E - strict F E ≤ windowGain (capped F E) z := by
  rw [sub_le_iff_le_add]
  apply (soft_le_envelope F E hz).trans
  apply envelope_le hz.le
  intro d hd P hp
  have h₁ : capped F E d z - capped F E d 0 ≤ windowGain (capped F E) z := by
    apply le_windowGain (t := envelope F E z) hd
    intro n hn
    have h := (score_nonneg _).trans ((fits_zero F E n (show (0:ℝ) ≤ 0 from le_rfl)).le_optimum)
    have hn' := h.trans (optimum_le_capped F E le_rfl hn le_rfl)
    exact (sub_le_self _ hn').trans (capped_le_envelope F E hz.le hn)
  have h₂ : capped F E d 0 ≤ strict F E := capped_le_envelope F E le_rfl hd
  have h₃ := hp.le_optimum.trans (optimum_le_capped F E hz.le hd le_rfl)
  linarith

/-- Both suprema converge to the same gap as the error decreases to zero. -/
theorem uniform_stability (E : V → V → Prop) :
    Tendsto (windowGain (optimum .complex E)) (𝓝[>] 0)
        (𝓝 (soft .complex E - strict .complex E)) ∧
    Tendsto (windowGain (capped .complex E)) (𝓝[>] 0)
        (𝓝 (soft .complex E - strict .complex E)) := by
  have h : Tendsto (windowGain (optimum .complex E)) (𝓝[>] 0)
      (𝓝 (soft .complex E - strict .complex E)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ha.trans_le (gap_le_cap_gain .complex E hz)).trans_le
        (cap_gain_le_fixed .complex E (le_of_lt hz))
    · intro a ha
      obtain ⟨t,ht,ht'⟩ := exists_between ha
      obtain ⟨w,hw,hu⟩ := uniform_window E ht
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)] with z hz hwz
      exact (windowGain_le (hu z (le_of_lt hz) (le_of_lt hwz))).trans_lt ht'
  refine ⟨h,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact gap_le_cap_gain .complex E hz
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact cap_gain_le_fixed .complex E (le_of_lt hz)

theorem stable_iff (E : V → V → Prop) :
    soft .complex E = strict .complex E ↔
      ∀ t : ℝ, 0 < t → ∃ w : ℝ, 0 < w ∧ ∀ z, 0 < z → z ≤ w → ∀ d, 0 < d →
        optimum .complex E d z ≤ optimum .complex E d 0 + t := by
  constructor
  · intro h t ht
    obtain ⟨w,hw,hu⟩ := uniform_window E (show soft .complex E - strict .complex E < t by
      rw [h,sub_self]; exact ht)
    exact ⟨w,hw,fun z hz hzw d hd => by linarith [hu z hz.le hzw d hd]⟩
  · intro h
    refine le_antisymm (le_of_not_gt ?_) (strict_le_soft .complex E)
    intro hlt
    obtain ⟨t,ht,ht'⟩ := exists_between (sub_pos.mpr hlt)
    obtain ⟨w,hw,hu⟩ := h t ht
    apply ht'.not_ge
    refine (gap_le_cap_gain .complex E hw).trans
      ((cap_gain_le_fixed .complex E hw.le).trans (windowGain_le ?_))
    exact fun d hd => by linarith [hu w hw le_rfl d hd]

end BoundaryDomains
