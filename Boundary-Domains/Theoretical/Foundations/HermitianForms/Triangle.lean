import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar inequality for three invariant Hermitian forms -/

noncomputable section
namespace BoundaryDomains.Forms

theorem scalar_numerator (a b : ℝ) :
    4 * ((a+b)*(1-(a+b)) + (9*(a+b)-8)*(a*b)) =
      (a+b)*(2-3*(a+b))^2 + (8-9*(a+b))*(a-b)^2 := by
  ring

theorem scalar_near_one (s p : ℝ) :
    s*(1-s) + (9*s-8)*p = 8*(s-1)^2 + (9*s-8)*(1-s+p) := by
  ring

theorem scalar_lower {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    (a+b)*((a-1/3)^2+(b-1/3)^2) * (1-(a+b)+a*b) ≤
      256*((a+b)*(1-(a+b)) + (9*(a+b)-8)*(a*b)) := by
  set s := a+b with hs
  set m := (a-1/3)^2+(b-1/3)^2 with hm
  set q := 1-s+a*b with hq
  set u := s*(1-s)+(9*s-8)*(a*b) with hu
  have h0 : 0 ≤ s := by linarith
  have h1 : s ≤ 2 := by linarith
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by
    rw [hm]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha'.le),mul_nonneg hb (sub_nonneg.mpr hb'.le)]
  have q0 : 0 ≤ q := by
    rw [hq,hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hb'.le)]
  have q1 : q ≤ 1 := by rw [hq,hs]; nlinarith
  have sm := mul_le_mul h1 m1 m0 (by norm_num)
  have smq := mul_le_mul_of_nonneg_left q1 (mul_nonneg h0 m0)
  have hform : 4*u = s*(2-3*s)^2+(8-9*s)*(a-b)^2 := by
    rw [hu,hs]
    exact scalar_numerator a b
  by_cases l : s ≤ 3/4
  · have aux : 2*m = (s-2/3)^2+(a-b)^2 := by rw [hm,hs]; ring
    have h : 2*s*m ≤ 4*u := by
      have h₂ := mul_le_mul_of_nonneg_right (show s ≤ 8-9*s by linarith) (sq_nonneg (a-b))
      have h₃ : (s-2/3)^2 ≤ (2-3*s)^2 := by nlinarith [sq_nonneg (s-2/3)]
      rw [hform,show 2*s*m = s*((s-2/3)^2+(a-b)^2) by rw [← aux]; ring, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left h₃ h0) h₂
    linarith [mul_nonneg h0 m0]
  by_cases j : s ≤ 8/9
  · have h₂ : 1/16 ≤ (2-3*s)^2 := by nlinarith [sq_nonneg (s-3/4)]
    have h₃ := mul_le_mul (show 3/4 ≤ s by linarith) h₂ (by norm_num) h0
    have h₄ := mul_nonneg (show 0 ≤ 8-9*s by linarith) (sq_nonneg (a-b))
    linarith
  by_cases k : s ≤ 17/18
  · have h₂ := mul_le_mul (show 8/9 ≤ s by linarith) (show 1/18 ≤ 1-s by linarith)
      (by norm_num) h0
    have h₃ := mul_nonneg (show 0 ≤ 9*s-8 by linarith) (mul_nonneg ha hb)
    linarith
  have h₂ := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 9*s-8 by linarith) q0
  have h₃ : u = 8*(s-1)^2+(9*s-8)*q := by rw [hu,hq,scalar_near_one]
  linarith [sq_nonneg (s-1), mul_le_mul_of_nonneg_right sm q0]

theorem scalar_certificate {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    (a+b)*((a-1/3)^2+(b-1/3)^2)/2048 ≤
      a/(1-a)*(b/(1-b))-1/4-
      (1+3*a)/(8*(1-a))*(a+2*b-1)-(1+3*b)/(8*(1-b))*(b+2*a-1) := by
  have h : 0 < 1-a := by linarith
  have h' : 0 < 1-b := by linarith
  have hq : 0 < 1-(a+b)+a*b := by nlinarith [mul_pos h h']
  have he : a/(1-a)*(b/(1-b))-1/4-
      (1+3*a)/(8*(1-a))*(a+2*b-1)-(1+3*b)/(8*(1-b))*(b+2*a-1) =
      ((a+b)*(1-(a+b))+(9*(a+b)-8)*(a*b))/(8*(1-(a+b)+a*b)) := by
    field_simp
    ring
  rw [he, le_div_iff₀ (by positivity)]
  linarith [scalar_lower ha ha' hb hb']

end BoundaryDomains.Forms
