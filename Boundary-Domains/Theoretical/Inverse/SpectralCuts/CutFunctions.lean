import Statement.Inverse.SpectralCuts.ContinuousCuts

/-! # Scalar estimates at a spectral threshold -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

theorem cutLevel_pos (n : ℕ) : 0 < cutLevel n := by
  unfold cutLevel
  positivity

theorem cutLevel_tendsto : Tendsto cutLevel atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cutLevel_antitone : Antitone cutLevel := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
    (add_le_add (by exact_mod_cast h) le_rfl)

theorem invAt_continuous (n : ℕ) : Continuous (invAt n) := by
  refine (continuous_const.max continuous_id).inv₀ fun x => ?_
  exact ((cutLevel_pos n).trans_le (le_max_left _ x)).ne'

theorem softAt_continuous (n : ℕ) : Continuous (softAt n) :=
  (invAt_continuous n).mul continuous_id

theorem aboveAt_continuous (n : ℕ) : Continuous (aboveAt n) :=
  (continuous_id.sub continuous_const).max continuous_const

theorem softAt_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ softAt n x :=
  mul_nonneg (inv_nonneg.mpr (hx.trans (le_max_right _ _))) hx

theorem softAt_le_one (n : ℕ) (x : ℝ) : softAt n x ≤ 1 := by
  unfold softAt invAt
  rw [inv_mul_le_iff₀ ((cutLevel_pos n).trans_le (le_max_left _ x)),mul_one]
  exact le_max_right _ _

theorem softAt_eq_one {n : ℕ} {x : ℝ} (hx : cutLevel n ≤ x) : softAt n x = 1 := by
  unfold softAt invAt
  rw [max_eq_right hx,inv_mul_cancel₀ ((cutLevel_pos n).trans_le hx).ne']

theorem softAt_mono {x : ℝ} (hx : 0 ≤ x) : Monotone fun n => softAt n x := by
  intro m n h
  apply mul_le_mul_of_nonneg_right _ hx
  exact (inv_le_inv₀ ((cutLevel_pos m).trans_le (le_max_left _ x))
    ((cutLevel_pos n).trans_le (le_max_left _ x))).mpr (max_le_max (cutLevel_antitone h) le_rfl)

theorem softAt_residual (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖x - x * softAt n x‖ ≤ cutLevel n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hx (softAt_le_one n x)))]
  rcases le_total (cutLevel n) x with h|h
  · rw [softAt_eq_one h,mul_one,sub_self]
    exact (cutLevel_pos n).le
  exact (sub_le_self _ (mul_nonneg hx (softAt_nonneg n hx))).trans h

theorem aboveAt_residual (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖x - aboveAt n x‖ ≤ cutLevel n := by
  unfold aboveAt
  rw [Real.norm_eq_abs,abs_le]
  have h := cutLevel_pos n
  rcases le_total (x - cutLevel n) 0 with hl|hl
  · rw [max_eq_right hl]
    constructor <;> linarith
  rw [max_eq_left hl]
  constructor <;> linarith

theorem aboveAt_fixed (n : ℕ) (x : ℝ) : aboveAt n x * softAt n x = aboveAt n x := by
  rcases le_total (cutLevel n) x with h|h
  · rw [softAt_eq_one h,mul_one]
  simp [aboveAt,max_eq_right (sub_nonpos.mpr h)]

end BoundaryDomains.Tracial
