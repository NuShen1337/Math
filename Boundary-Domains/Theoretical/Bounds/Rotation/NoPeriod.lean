import Theoretical.Bounds.Rotation.Recursions
import Mathlib.Data.Nat.Prime.Int

/-! # The return cannot fix the first coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem scaled_integral (hp : p.Prime) {a : ℤ} (ha : ¬ (p:ℤ) ∣ a)
    {v : ℕ → ℝ} (hz : v 0 = 1) (ho : (p:ℝ)*(2*v 1) = a)
    (hr : ∀ n, v (n+2)+v n = 2*v 1*v (n+1)) (n : ℕ) :
    ∃ x y : ℤ, (p:ℝ)^n*(2*v n) = x ∧ (p:ℝ)^(n+1)*(2*v (n+1)) = y ∧ ¬(p:ℤ) ∣ y := by
  induction n with
  | zero =>
    exact ⟨2,a,by simp [hz],by simpa using ho,ha⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy,hnd⟩ := ih
    refine ⟨y,a*y-(p:ℤ)^2*x,hy,?_,?_⟩
    · push_cast
      rw [← hx,← hy,← ho,show v (n+2) = 2*v 1*v (n+1)-v n from eq_sub_of_add_eq (hr n)]
      ring
    intro h
    have hd : (p:ℤ) ∣ (p:ℤ)^2*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have hd' := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ((dvd_sub_left hd).mp h)
    exact hd'.elim ha hnd

theorem no_return (hp : p.Prime) {a : ℤ} (ha : ¬(p:ℤ) ∣ a)
    (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (ht : (p:ℝ)*(2*(2/(1+w ⬝ᵥ w)-1)) = a) (hk : 0 < k) :
    pulse (turn e w) e k ≠ 1 := by
  cases k with
  | zero => omega
  | succ n =>
    rw [← pulse_one he hw] at ht
    obtain ⟨x,y,_,hy,hnd⟩ := scaled_integral hp ha
      (show pulse (turn e w) e 0 = 1 by simp [pulse,he]) ht (trace_recursion he hw) n
    intro h
    rw [h,mul_one] at hy
    have h' : (p:ℤ)^(n+1)*2 = y := by exact_mod_cast hy
    apply hnd
    rw [← h']
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

theorem large_projection {g y' : ℝ} (hg : 0 < g) (ha : a ≠ 1)
    (ht : a^2+b^2*g = 1) (hu : a*t+b*y' ≤ t) (hl : a*t+(-b)*y' ≤ t) :
    (1+a)*y'^2 ≤ (1-a)*g*t^2 := by
  have hh : a < 1 := lt_of_le_of_ne (by nlinarith [mul_nonneg (sq_nonneg b) hg.le]) ha
  have hm : b^2*y'^2 ≤ (1-a)^2*t^2 := by
    rw [← mul_pow,← mul_pow]
    exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith,by linarith⟩).trans (le_abs_self _))
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hh)).mp
  have hb : (1-a)*(1+a) = b^2*g := by nlinarith
  rw [← mul_assoc,hb]
  linarith only [mul_le_mul_of_nonneg_left hm hg.le]

end BoundaryDomains.Bounds.Congruence
