import Paper.Foundations.Costs.FinitePrice

/-! # The limiting penalty and the limiting trace window -/

noncomputable section
namespace BoundaryDomains

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ} {z ε l : ℝ}

theorem beta_tendsto (E : V → V → Prop) :
    Tendsto (beta E) atTop (𝓝 (soft .complex E)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact ha.trans_le (soft_le_beta E hx)
  · intro a ha
    obtain ⟨z,hz,hza⟩ := ((eventually_mem_nhdsWithin).and
      ((envelope_tendsto .complex E).eventually (gt_mem_nhds ha))).exists
    change 0 < z at hz
    filter_upwards [eventually_ge_atTop (1/z^2)] with x hx
    exact ((beta_antitone E (by positivity) hx).trans (beta_le_window E hz)).trans_lt hza

theorem traceValue_tendsto (E : V → V → Prop) :
    Tendsto (traceValue E) (𝓝[>] 0) (𝓝 (soft .complex E)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ha.trans_le (soft_le_traceValue E hx)
  · intro a ha
    obtain ⟨l,hl,hla⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((beta_tendsto E).eventually (gt_mem_nhds ha))).exists
    have hlim : Tendsto (fun x : ℝ => beta E l + l * ((Fintype.card V:ℝ)^2*x))
        (𝓝[>] 0) (𝓝 (beta E l)) := by
      have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hh.const_mul ((Fintype.card V:ℝ)^2)).const_mul l |>.const_add (beta E l)
    filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hla)] with x hx h
    exact (traceValue_le_beta_add E (le_of_lt hx) hl).trans_lt h

theorem price_plateau (hz : 0 < z) (hf : envelope .complex E z = soft .complex E)
    (hl : 1/z^2 ≤ l) : beta E l = soft .complex E := by
  have hp : 0 < 1/z^2 := by positivity
  exact le_antisymm (((beta_antitone E hp.le hl).trans (beta_le_window E hz)).trans hf.le)
    (soft_le_beta E (hp.le.trans hl))

theorem strict_of_zero_traceError (hd : 0 < d) {P : Table V d}
    (hp : ∀ v, IsProjection (P v)) (hzero : traceError E P = 0) :
    score P ≤ strict .complex E := by
  have h₁ : score P ≤ optimum .complex E d 0 := by
    rw [← fixed_order_limit E hd]
    refine le_csInf ⟨_,1,zero_lt_one,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨Q,hq,h⟩ := trace_to_window E P hp hz
    rw [hzero,zero_div,sub_zero] at h
    exact h.trans hq.le_optimum
  obtain ⟨P₀,hp₀,hs⟩ := optimum_attained .complex E d (le_refl (0:ℝ))
  rw [← hs] at h₁
  exact h₁.trans (hp₀.le_envelope hd)

theorem price_nonattainment (hz : 0 < z) (hf : envelope .complex E z = soft .complex E)
    (hg : strict .complex E < soft .complex E) (hl : 1/z^2 < l) :
    beta E l ∉ rewardedScores E l := by
  rintro ⟨d,hd,P,hp,h⟩
  rw [price_plateau hz hf hl.le] at h
  rcases (traceError_nonneg E hp).eq_or_lt with he|he
  · have hv := strict_of_zero_traceError hd hp he.symm
    rw [← he,mul_zero,sub_zero] at h
    exact (hv.trans_lt hg).ne h
  · have hv := rewarded_le_beta E hd hp (by positivity : 0 ≤ 1/z^2)
    rw [price_plateau hz hf le_rfl] at hv
    exact (sub_lt_sub_left (mul_lt_mul_of_pos_right hl he) (score P)).not_ge
      (hv.trans h.ge)

end BoundaryDomains
