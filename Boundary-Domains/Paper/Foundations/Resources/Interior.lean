import Statement.Foundations.Experiments.InteriorData
import Paper.Foundations.Resources.Limits
import Theoretical.Foundations.Tables.Edge

/-! # Same-order interpolation and recovery from two interior values -/

noncomputable section
namespace BoundaryDomains
open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] (F : Coeff) (E : V → V → Prop)
  {θ z : ℝ}

theorem optimum_nonnegative (d : ℕ) (hz : 0 ≤ z) : 0 ≤ optimum F E d z :=
  (score_nonneg _).trans (fits_zero F E d hz).le_optimum

theorem strict_vertex (v : V) (hv : ¬E v v) : 1 ≤ strict F E := by
  classical
  let P : Table V 1 := fun i => if i = v then 1 else 0
  have hp : Fits F E 0 P := by
    constructor
    · intro i
      unfold P
      split
      · exact projection_one 1
      · exact projection_zero 1
    · intro i a b
      unfold P
      split
      · exact admits_one_matrix F _ _
      · exact F.zero
    · intro i j hij
      by_cases hi : i = v
      · subst i
        have hj : j ≠ v := by rintro rfl; contradiction
        simp [P,hj]
      · simp [P,hi]
  have h : totalRank P = 1 := by
    rw [totalRank,Finset.sum_eq_single v]
    · simp [P]
    · intro j _ hj
      simp [P,hj]
    · simp
  have hscore : score P = 1 := by simp [score,h]
  exact hscore ▸ hp.le_envelope Nat.one_pos

theorem mixed_supremum (ht : 0 ≤ θ) (hu : θ ≤ 1) (hz : 0 ≤ z) :
    sSup (mixedScores F E θ z) = envelope F E z ^ (1-θ) * strict F E ^ θ := by
  have up : ∀ s ∈ mixedScores F E θ z, s ≤ envelope F E z ^ (1-θ) * strict F E ^ θ := by
    rintro _ ⟨d,hd,rfl⟩
    have h₁ := optimum_nonnegative F E d hz
    have h₂ := optimum_nonnegative F E d (le_refl (0:ℝ))
    exact mul_le_mul
      (Real.rpow_le_rpow h₁ (optimum_le_envelope F E hd hz) (sub_nonneg.mpr hu))
      (Real.rpow_le_rpow h₂ (optimum_le_envelope F E hd le_rfl) ht)
      (Real.rpow_nonneg h₂ _) (Real.rpow_nonneg (h₁.trans (optimum_le_envelope F E hd hz)) _)
  refine le_antisymm (csSup_le ⟨_,1,Nat.one_pos,rfl⟩ up) ?_
  have h₁ := (optimum_tendsto F E hz).rpow_const (Or.inr (sub_nonneg.mpr hu))
  have h₂ := (optimum_tendsto F E (le_refl (0:ℝ))).rpow_const (Or.inr ht)
  apply le_of_tendsto (h₁.mul h₂)
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact le_csSup ⟨_,up⟩ ⟨d,hd,rfl⟩

theorem mixed_limit (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    Tendsto (fun z => sSup (mixedScores F E θ z)) (𝓝[>] 0)
      (𝓝 (soft F E ^ (1-θ) * strict F E ^ θ)) := by
  apply (((envelope_tendsto F E).rpow_const (Or.inr (sub_nonneg.mpr hu))).mul
    (tendsto_const_nhds (x := strict F E ^ θ))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (mixed_supremum F E ht hu (Set.mem_Ioi.mp hz).le).symm

theorem interior_value (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    interior F E θ = soft F E ^ (1-θ) * strict F E ^ θ :=
  (mixed_limit F E ht hu).limUnder_eq

theorem two_readings (v : V) (hv : ¬E v v) :
    let x := interior F E (1/3)
    let y := interior F E (2/3)
    x^2/y = soft F E ∧ y^2/x = strict F E ∧
    soft F E - strict F E = (x-y) * (3 + (x-y)^2 / (x*y)) := by
  have hA : 0 < strict F E := lt_of_lt_of_le zero_lt_one (strict_vertex F E v hv)
  have ha := hA.trans_le (strict_le_soft F E)
  dsimp only
  rw [interior_value F E (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num),
    interior_value F E (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)]
  let x := soft F E ^ (1-1/3:ℝ) * strict F E ^ (1/3:ℝ)
  let y := soft F E ^ (1-2/3:ℝ) * strict F E ^ (2/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have h₁ : x^3 = soft F E ^ 2 * strict F E := by
    unfold x
    rw [mul_pow,← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast hA.le]
    norm_num
  have h₂ : y^3 = soft F E * strict F E ^ 2 := by
    unfold y
    rw [mul_pow,← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast hA.le]
    norm_num
  obtain ⟨hu,hv'⟩ := recover_endpoints hx hy h₁ h₂
  have hg := interior_gap hx hy
  rw [hu,hv'] at hg
  exact ⟨hu,hv',hg⟩

end BoundaryDomains
