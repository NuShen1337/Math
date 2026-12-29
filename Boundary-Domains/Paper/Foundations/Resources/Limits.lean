import Paper.Foundations.Resources.Budget

/-! # All six orders of the dimension, denominator and error limits -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat
variable {V : Type*} [Fintype V]

theorem envelope_tendsto (F : Coeff) (E : V → V → Prop) :
    Tendsto (envelope F E) (𝓝[>] 0) (𝓝 (soft F E)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ha.trans_le (soft_le_envelope F E hz)
  · intro a ha
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt
      (show {s | ∃ z : ℝ, 0 < z ∧ envelope F E z = s}.Nonempty from ⟨_,1,zero_lt_one,rfl⟩) ha
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)] with z hz h
    exact (envelope_mono F E (le_of_lt hz) (le_of_lt h)).trans_lt he

theorem rational_cap_tendsto (E : V → V → Prop) {D : ℕ} (hD : 0 < D) :
    Tendsto (capped .rational E D) (𝓝[>] 0) (𝓝 (capped .real E D 0)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    apply ha.trans_le
    refine capped_le hD fun d hd hb => ?_
    have h : Reaches .real E 0 (optimum .real E d 0) d := (reaches_iff hd le_rfl).mpr le_rfl
    exact ((reaches_iff hd (le_of_lt hz)).mp (h.rational_of_real hz)).trans
      (optimum_le_capped _ _ (le_of_lt hz) hd hb)
  · intro a ha
    obtain ⟨w,hw,hw'⟩ := exists_between ha
    have h : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ d ∈ Finset.Icc 1 D, optimum .rational E d z ≤ w := by
      refine (Finset.eventually_all _).mpr ?_
      intro d hd
      obtain ⟨hd,hb⟩ := Finset.mem_Icc.mp hd
      have h₁ := (rational_fixed_limit E hd).trans_lt
        ((optimum_le_capped .real E le_rfl hd hb).trans_lt hw)
      obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := exists_lt_of_csInf_lt
        (show {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s}.Nonempty from
          ⟨_,1,zero_lt_one,rfl⟩) h₁
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with z hz h
      exact (optimum_mono .rational E d (le_of_lt hz) (le_of_lt h)).trans he.le
    filter_upwards [h] with z hz
    exact (capped_le hD fun d hd hb => hz d (Finset.mem_Icc.mpr ⟨hd,hb⟩)).trans_lt hw'

theorem middle_budget_limit (E : V → V → Prop) :
    Tendsto (fun D : ℕ => limUnder (𝓝[>] 0) (budgetValue E D ⊤)) atTop
      (𝓝 (strict .complex E)) := by
  rw [strict,← real_eq_complex _ le_rfl]
  refine (capped_tendsto .real E le_rfl).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  symm
  apply Tendsto.limUnder_eq
  refine (rational_cap_tendsto E hD).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (budget_without_denominator E hD (le_of_lt hz)).symm

theorem soft_budget_limit (E : V → V → Prop) :
    Tendsto (budgetValue E ⊤ ⊤) (𝓝[>] 0) (𝓝 (soft .complex E)) := by
  rw [← soft_invariant .rational E]
  refine (envelope_tendsto .rational E).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (unlimited_budget E (le_of_lt hz)).symm

/-- From the innermost limit outward, the six lines are zBD, zDB,
DzB, BzD, BDz, DBz. The preceding lemmas prove convergence at each step. -/
theorem six_limits (E : V → V → Prop) :
    (limUnder atTop fun D : ℕ => limUnder atTop fun B : ℕ =>
      limUnder (𝓝[>] 0) (budgetValue E D B)) = strict .rational E ∧
    (limUnder atTop fun B : ℕ => limUnder atTop fun D : ℕ =>
      limUnder (𝓝[>] 0) (budgetValue E D B)) = strict .rational E ∧
    (limUnder atTop fun B : ℕ => limUnder (𝓝[>] 0) fun z : ℝ =>
      limUnder atTop fun D : ℕ => budgetValue E D B z) = strict .rational E ∧
    (limUnder atTop fun D : ℕ => limUnder (𝓝[>] 0) fun z : ℝ =>
      limUnder atTop fun B : ℕ => budgetValue E D B z) = strict .complex E ∧
    (limUnder (𝓝[>] 0) fun z : ℝ => limUnder atTop fun D : ℕ =>
      limUnder atTop fun B : ℕ => budgetValue E D B z) = soft .complex E ∧
    (limUnder (𝓝[>] 0) fun z : ℝ => limUnder atTop fun B : ℕ =>
      limUnder atTop fun D : ℕ => budgetValue E D B z) = soft .complex E := by
  have rD (B : ℕ∞) (z : ℝ) := (release_dimension E B z).limUnder_eq
  have rB (D : ℕ∞) (z : ℝ) := (release_denominator E D z).limUnder_eq
  have rz (D : ℕ∞) (B : ℕ) := (close_budget_window E D B).limUnder_eq
  have hq : budgetValue E ⊤ ⊤ 0 = strict .rational E := unlimited_budget E le_rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp_rw [rz,rB,rD,hq]
  · simp_rw [rz,rD,rB,hq]
  · simp_rw [rD,rz,rB,hq]
  · simp_rw [rB]
    exact (middle_budget_limit E).limUnder_eq
  · simp_rw [rB,rD]
    exact (soft_budget_limit E).limUnder_eq
  · simp_rw [rD,rB]
    exact (soft_budget_limit E).limUnder_eq

end BoundaryDomains
