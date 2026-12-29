import Paper.Inverse.Realization.PlateauSlope
import Paper.Foundations.Costs.PriceLimit

/-! # The value at zero and the intercept of the positive-window slope -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {q δ x : ℝ}

theorem zero_expense_value (E : V → V → Prop) (i : Aggregation) :
    value i E 0 = strict .complex E := by
  apply le_antisymm
  · apply csSup_le (readings_exist i E (le_refl 0))
    rintro _ ⟨d,hd,P,hp,hx,rfl⟩
    apply strict_of_zero_traceError hd hp
    by_cases h : (edges E).Nonempty
    · have ht := (total_le i E P).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)
      exact le_antisymm (nonpos_of_mul_nonpos_right ht (fee_pos h i)) (traceError_nonneg E hp)
    · rw [← total_error,expense,not_nonempty_iff_eq_empty.mp h,sum_empty]
  · apply csSup_le (spectrum_nonempty .complex E (le_refl 0))
    rintro _ ⟨d,hd,P,hp,rfl⟩
    exact le_csSup (readings_bdd i E 0) ⟨d,hd,P,hp.proj,by simpa using operator_bound i hd hp,rfl⟩

theorem full_expense_value (h : (edges E).Nonempty) (i : Aggregation) (hx : fee i E ≤ x) :
    value i E x = (Fintype.card V : ℝ) := by
  have hm : (Fintype.card V : ℝ) ∈ readings i E x :=
    ⟨1,one_pos,fun _ => 1,fun _ => projection_one 1,(full_fee h i).le.trans hx,full_score V⟩
  refine le_antisymm (csSup_le ⟨_,hm⟩ ?_) (le_csSup (readings_bdd _ _ _) hm)
  rintro _ ⟨_,_,P,_,_,rfl⟩
  exact score_le P

theorem value_from_secant (i : Aggregation) {c : ℝ}
    (hs : Tendsto (fun x => (value i E x - q) / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (value i E) (𝓝[>] 0) (𝓝 q) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hs.mul hid).const_add q
  rw [mul_zero,add_zero] at ht
  have hv : Tendsto (value i E) (𝓝[>] 0) (𝓝 q) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    rw [div_mul_cancel₀ _ hx.ne']
    ring
  exact hv

theorem plateau_intercept (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q) (i : Aggregation) :
    value i E 0 = strict .complex E ∧ Tendsto (value i E) (𝓝[>] 0) (𝓝 q) ∧
      (Tendsto (value i E) (𝓝[>] 0) (𝓝 (value i E 0)) ↔ strict .complex E = q) := by
  have hv := value_from_secant i (right_limit hδ hq he i)
  refine ⟨zero_expense_value E i,hv,?_⟩
  rw [zero_expense_value]
  exact ⟨fun h => tendsto_nhds_unique h hv, fun h => h.symm ▸ hv⟩

theorem finite_right_slope_iff (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q) (i : Aggregation) (c : ℝ) :
    Tendsto (fun x => (value i E x - value i E 0) / x) (𝓝[>] 0) (𝓝 c) ↔
      strict .complex E = q ∧ c = slope i E q := by
  obtain ⟨h0,_,hc⟩ := plateau_intercept hδ hq he i
  have ht := right_limit hδ hq he i
  constructor
  · intro h
    have hq' := hc.mp (value_from_secant i h)
    rw [h0,hq'] at h
    exact ⟨hq',tendsto_nhds_unique h ht⟩
  · rintro ⟨ha,rfl⟩
    rw [h0,ha]
    exact ht

end BoundaryDomains.Plateau
