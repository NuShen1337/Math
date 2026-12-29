import Paper.Foundations.Packing.GameTrace

/-! # Quantitative comparisons before either the dimension or the penalty tends to infinity -/

noncomputable section
namespace BoundaryDomains

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ} {z ε l : ℝ}

theorem envelope_le_traceValue (E : V → V → Prop) (hz : 0 ≤ z) :
    envelope .complex E z ≤ traceValue E (z^2) := by
  refine envelope_le hz fun d hd P h => ?_
  exact le_csSup (traceSpectrum_bdd E _) ⟨d,hd,P,h.proj,h.trace_window,rfl⟩

theorem traceValue_mono (E : V → V → Prop) (he : 0 ≤ ε) (hez : ε ≤ z) :
    traceValue E ε ≤ traceValue E z := by
  refine csSup_le (traceSpectrum_nonempty E he) ?_
  rintro _ ⟨d,hd,P,hp,h,rfl⟩
  refine le_csSup (traceSpectrum_bdd E _) ⟨d,hd,P,hp,?_,rfl⟩
  intro u v hE
  exact (h u v hE).trans (mul_le_mul_of_nonneg_left hez (Nat.cast_nonneg d))

theorem soft_le_traceValue (E : V → V → Prop) (he : 0 < ε) :
    soft .complex E ≤ traceValue E ε := by
  have h := envelope_le_traceValue E (Real.sqrt_nonneg ε)
  rw [Real.sq_sqrt he.le] at h
  exact (soft_le_envelope _ _ (Real.sqrt_pos.2 he)).trans h

theorem rewarded_le_beta {P : Table V d} (E : V → V → Prop)
    (hd : 0 < d) (hp : ∀ v, IsProjection (P v)) (hl : 0 ≤ l) :
    score P - l * traceError E P ≤ beta E l := by
  exact le_csSup (rewardedScores_bdd E hl) ⟨d,hd,P,hp,rfl⟩

theorem beta_antitone (E : V → V → Prop) (hl : 0 ≤ l) (hlz : l ≤ z) :
    beta E z ≤ beta E l := by
  refine csSup_le (rewardedScores_nonempty E _) ?_
  rintro _ ⟨d,hd,P,hp,rfl⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hlz (traceError_nonneg E hp)) _).trans
    (rewarded_le_beta E hd hp hl)

theorem traceValue_le_beta_add (E : V → V → Prop) (he : 0 ≤ ε) (hl : 0 ≤ l) :
    traceValue E ε ≤ beta E l + l * ((Fintype.card V:ℝ)^2*ε) := by
  refine csSup_le (traceSpectrum_nonempty E he) ?_
  rintro _ ⟨d,hd,P,hp,h,rfl⟩
  have h₁ := rewarded_le_beta E hd hp hl
  exact (sub_le_iff_le_add.mp h₁).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (traceError_le hd he h) hl))

theorem soft_le_beta (E : V → V → Prop) (hl : 0 ≤ l) :
    soft .complex E ≤ beta E l := by
  have hlim : Tendsto (fun x : ℝ => beta E l + l * ((Fintype.card V:ℝ)^2*x))
      (𝓝[>] 0) (𝓝 (beta E l)) := by
    have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.const_mul ((Fintype.card V:ℝ)^2)).const_mul l |>.const_add (beta E l)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (soft_le_traceValue E hx).trans (traceValue_le_beta_add E (le_of_lt hx) hl)

theorem beta_le_window (E : V → V → Prop) (hz : 0 < z) :
    beta E (1/z^2) ≤ envelope .complex E z := by
  refine csSup_le (rewardedScores_nonempty E _) ?_
  rintro _ ⟨d,hd,P,hp,rfl⟩
  obtain ⟨Q,hq,hl⟩ := trace_to_window E P hp hz
  rw [div_mul_eq_mul_div,one_mul]
  exact hl.trans (hq.le_envelope hd)

theorem price_bounds (E : V → V → Prop) (hl : 0 < l) :
    soft .complex E ≤ beta E l ∧ beta E l ≤ envelope .complex E (Real.sqrt (1/l)) := by
  have h := beta_le_window E (Real.sqrt_pos.mpr (by positivity : 0 < 1/l))
  rw [Real.sq_sqrt (by positivity),one_div_one_div] at h
  exact ⟨soft_le_beta E hl.le,h⟩

end BoundaryDomains
