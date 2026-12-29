import Theoretical.Inverse.Spectra.SpectralBand
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scalar inequalities for the ordered clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem power_difference (hq : 0 < q) (hp : q ≤ p)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y^p - x^p ≤ (p:ℝ)*(y^q-x^q) := by
  have hx' := hxy.trans hy
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hdelta := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy q)
  induction p,hp using Nat.le_induction with
  | base => exact le_mul_of_one_le_left hdelta hq'
  | succ p hp ih =>
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx hx' (show q-1 ≤ p from by omega)) (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (q-1)) (hx.trans hxy)
    have h₃ := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy p))
    have eq (u : ℝ) : u^(q-1)*u = u^q := by rw [← pow_succ,Nat.sub_add_cancel hq]
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith [eq x,eq y]

theorem clock_mono (hq : 0 < q) (hp : q ≤ p) (hc : 0 ≤ c)
    (ha : c*p ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    a*x^q-c*x^p ≤ a*y^q-c*y^p := by
  have h := mul_le_mul_of_nonneg_left (power_difference hq hp hx hxy hy) hc
  nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy q))]

theorem clock_constants (hq : 0 < q) (hp : q ≤ p) :
    let b : ℝ := 1/(32*p)
    0 < b ∧ b ≤ 1/32 ∧ 2*b*p ≤ 1-b := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hq.trans_le hp
  have hy : 0 < (p:ℝ) := by linarith
  have hlo : 1/(32*(p:ℝ)) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hval : 2*(1/(32*(p:ℝ)))*p = 1/16 := by field_simp; ring
  exact ⟨by positivity,hlo,by linarith⟩

theorem power_ratio (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x)
    (hlo : a*x^q ≤ y) (hhi : y ≤ x^q) (p : ℕ) :
    y ^ ((p:ℝ)/q) ≤ x^p ∧ x^p ≤ a ^ (-((p:ℝ)/q)) * y ^ ((p:ℝ)/q) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hn : 0 ≤ y := le_trans (by positivity) hlo
  have he : (x^q)^((p:ℝ)/q) = x^p := by
    rw [← Real.rpow_natCast_mul hx,mul_div_cancel₀ _ hq',Real.rpow_natCast]
  refine ⟨(Real.rpow_le_rpow hn hhi (by positivity : (0:ℝ) ≤ (p:ℝ)/q)).trans_eq he,?_⟩
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ a*x^q) hlo
    (by positivity : (0:ℝ) ≤ (p:ℝ)/q)
  rw [Real.mul_rpow ha.le (by positivity),he] at ht
  rw [Real.rpow_neg ha.le]
  exact (le_inv_mul_iff₀ (by positivity)).mpr ht

end BoundaryDomains.Clock
