import Theoretical.Foundations.RankObstruction.RankCost
import Theoretical.Foundations.RankObstruction.Conjugation
import Statement.Foundations.Experiments.Model
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module

/-! # Separating the two quadratic factors without changing the adjoint -/

noncomputable section
namespace BoundaryDomains.RankCost

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

theorem trace_change : ∃ σ : ℂ ≃+* ℂ, σ smallTrace = largeTrace := by
  obtain ⟨σ,hσ⟩ := Conjugates.conjugate_sqrt13
  have htwo : σ 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  exact ⟨σ,by simp [smallTrace,largeTrace,hσ,htwo]⟩

theorem expanding_root : ∃ a : ℂ, 3/2 < ‖a‖ ∧ a+a⁻¹ = largeTrace := by
  let x := (1+Real.sqrt 13)/2
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have hx : (9:ℝ)/4 < x := by
    unfold x
    nlinarith [Real.sqrt_nonneg 13]
  have hsq : 0 ≤ x^2-4 := by nlinarith
  let y := Real.sqrt (x^2-4)
  have hy : y^2=x^2-4 := Real.sq_sqrt hsq
  have hy' : 1 < y := by nlinarith [show 0 ≤ y from Real.sqrt_nonneg _]
  let t := (x+y)/2
  have ht : 3/2 < t := by unfold t; linarith
  have he : t + t⁻¹ = x := by
    have ht0 : t ≠ 0 := by linarith
    field_simp
    unfold t
    nlinarith
  refine ⟨(t:ℂ),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)]
    exact ht
  · rw [← Complex.ofReal_inv,← Complex.ofReal_add,he]
    simp [x,largeTrace]

theorem factor_quartic (Z : Sq d) :
    quartic Z = quadratic smallTrace Z * quadratic largeTrace Z := by
  have hr : (Real.sqrt 13 : ℂ)^2=13 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13))
  have hs : smallTrace+largeTrace=1 := by unfold smallTrace largeTrace; ring
  have hp : smallTrace*largeTrace = -3 := by
    unfold smallTrace largeTrace
    linear_combination -hr/4
  have he : quadratic smallTrace Z * quadratic largeTrace Z =
      Z^4-(smallTrace+largeTrace) • Z^3 + (2+smallTrace*largeTrace) • Z^2 -
        (smallTrace+largeTrace) • Z + 1 := by
    unfold quadratic
    simp only [mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,← pow_succ,← pow_succ',← sq,← pow_mul]
    module
  rw [he,hs,hp,show (2:ℂ)+ -3 = -1 by norm_num,neg_one_smul,one_smul,one_smul]
  unfold quartic
  abel

theorem factor_real {a : ℂ} (ha : a ≠ 0) (hs : a+a⁻¹=largeTrace) (Z : Sq d) :
    quadratic largeTrace Z = shifted a Z * shifted a⁻¹ Z := by
  unfold quadratic shifted
  rw [← hs,mul_sub,sub_mul,sub_mul,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_one,mul_one,one_mul,smul_smul,mul_inv_cancel₀ ha,one_smul,sq,
      add_smul]
  abel

theorem real_shifts_unit [NeZero d] {Z : Sq d} (hZ : Z ∈ unitary (Sq d))
    {a : ℂ} (ha : 1 < ‖a‖) : IsUnit (shifted a Z) ∧ IsUnit (shifted a⁻¹ Z) := by
  have h : a ≠ 0 := by intro h; norm_num [h] at ha
  have hi : ‖a⁻¹ • Z‖ < 1 := by
    rw [norm_smul,norm_inv,CStarRing.norm_of_mem_unitary hZ,mul_one]
    exact inv_lt_one_of_one_lt₀ ha
  have hi' : ‖a⁻¹ • star Z‖ < 1 := by simpa only [norm_smul,norm_star] using hi
  constructor
  · have e : shifted a Z = (-a) • (1-a⁻¹ • Z) := by
      rw [neg_smul,smul_sub,smul_smul,mul_inv_cancel₀ h,one_smul,neg_sub]
      rfl
    rw [e]
    exact (isUnit_one_sub_of_norm_lt_one hi).smul (Units.mk0 _ (neg_ne_zero.mpr h))
  · have hz : IsUnit Z := ⟨⟨Z,star Z,Unitary.mul_star_self_of_mem hZ,
        Unitary.star_mul_self_of_mem hZ⟩,rfl⟩
    have e : shifted a⁻¹ Z = Z * (1-a⁻¹ • star Z) := by
      rw [mul_sub,mul_one,mul_smul_comm,Unitary.mul_star_self_of_mem hZ]
      rfl
    rw [e]
    exact hz.mul (isUnit_one_sub_of_norm_lt_one hi')

theorem rank_of_unitary_quartic [NeZero d] {Z : Sq d} (hZ : Z ∈ unitary (Sq d)) :
    (quartic Z).rank = (quadratic smallTrace Z).rank := by
  obtain ⟨a,ha,hs⟩ := expanding_root
  obtain ⟨h1,h2⟩ := real_shifts_unit hZ (show 1 < ‖a‖ by linarith)
  have h : a ≠ 0 := by intro h; norm_num [h] at ha
  rw [factor_quartic,factor_real h hs,
      rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (h1.mul h2))]

end BoundaryDomains.RankCost
