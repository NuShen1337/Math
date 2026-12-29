import Statement.Foundations.Scales.ScaleData
import Mathlib.Data.ZMod.Basic

/-! # Descent on a common denominator for rational sums of squares -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem clear_three (c : ℕ) {x y z : ℚ} (he : x^2+y^2+z^2=c) :
    ∃ (s : ℕ) (a b f : ℤ), 0 < s ∧ a^2+b^2+f^2=(c:ℤ)*s^2 ∧ (z = 0 → f = 0) := by
  let s := x.den*y.den*z.den
  let a := x.num*y.den*z.den
  let b := y.num*x.den*z.den
  let f := z.num*x.den*y.den
  refine ⟨s,a,b,f,Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos,?_,?_⟩
  · have ha : (a:ℚ) = x*s := by unfold a s;push_cast;rw [← Rat.mul_den_eq_num];ring
    have hb : (b:ℚ) = y*s := by unfold b s;push_cast;rw [← Rat.mul_den_eq_num];ring
    have hf : (f:ℚ) = z*s := by unfold f s;push_cast;rw [← Rat.mul_den_eq_num];ring
    have hq : (a:ℚ)^2+b^2+f^2=(c:ℚ)*s^2 := by rw [ha,hb,hf,← he];ring
    exact_mod_cast hq
  · intro h
    simp [f,h]

theorem square_descent {p c : ℕ} (hp : 1 < p)
    (localTest : ∀ (x y z : ℤ) (s : ℕ), x^2+y^2+z^2=(c:ℤ)*s^2 → (c = 3 → z = 0) →
      (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ p ∣ s)
    (s : ℕ) (hs : 0 < s) (x y z : ℤ) (hz : c = 3 → z = 0) :
    x^2+y^2+z^2 ≠ (c:ℤ)*s^2 := by
  induction s using Nat.strong_induction_on generalizing x y z with
  | h s ih =>
    intro he
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨r,rfl⟩⟩ := localTest x y z s he hz
    have hr := Nat.pos_of_mul_pos_left hs
    have hp' : (p:ℤ) ≠ 0 := by omega
    refine ih r (by nlinarith) hr u v w (fun h => (mul_eq_zero.mp (hz h)).resolve_left hp') ?_
    push_cast at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hp')
    linear_combination he

end BoundaryDomains.Factor
