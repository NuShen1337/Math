import Theoretical.Bounds.PortTests.WindowBounds

/-! # Absorbing the common-scale overhead in the weighted estimate -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem dimension_extra (hr : 0 < r) (p : ℕ) :
    2*p*(2*r-1+20+1) + 2*(2*r-1+20+1)*20 ≤ (2*p+40)*22*r := by
  have h : 2*r-1+20+1 ≤ 22*r := by omega
  calc
    _ = (2*p+40)*(2*r-1+20+1) := by ring
    _ ≤ (2*p+40)*(22*r) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem reduce_upper {C : ℝ} (hr : 0 < r) (ht : 1 ≤ t) (he : 0 ≤ e) (he' : e ≤ 1)
    (hc : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (p : ℕ)
    (hu : (m:ℝ) ≤ C*r*window t (a*e))
    (h₁ : n ≤ m + 2*p*(2*r-1+20+1) + 2*(2*r-1+20+1)*20) :
    (n:ℝ) ≤ (C/a+(2*p+40)*22)*r*window t e := by
  have h₂ : n ≤ m + (2*p+40)*22*r := by
    rw [Nat.add_assoc] at h₁
    exact h₁.trans (Nat.add_le_add_left (dimension_extra hr p) _)
  have h₃ : (m:ℝ) ≤ C/a*r*window t e := by
    have h := mul_le_mul_of_nonneg_left (window_upper ht he ha ha')
      (show 0 ≤ C/a*r by positivity)
    apply hu.trans
    calc
      _ = C/a*r*(a*window t (a*e)) := by field_simp
      _ ≤ _ := by linarith
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at h₄
  have h₅ := le_mul_of_one_le_right (show 0 ≤ (2*(p:ℝ)+40)*22*r by positivity) (window_ge ht he he')
  linarith

theorem reduce_lower (ht : 1 ≤ t) (he : 0 ≤ e) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2)
    (hl : (r:ℝ)*window t (12*e/h)/(1+24*4000*20) ≤ m) :
    (r:ℝ)*window t e / ((12/h)*(1+24*4000*20)) ≤ m := by
  have h₁ : 1 ≤ 12/h := (le_div_iff₀ hh).mpr (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (window_lower ht he h₁) (Nat.cast_nonneg r)
  rw [show 12/h*e = 12*e/h by ring] at h₂
  rw [div_le_iff₀ (by positivity)]
  apply h₂.trans
  rw [div_le_iff₀ (by norm_num)] at hl
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 12/h by positivity)
  linarith

end BoundaryDomains.Bounds.Port
