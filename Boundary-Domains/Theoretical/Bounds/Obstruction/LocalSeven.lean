import Theoretical.Foundations.Scales.ClearSquares

/-! # The square residues modulo eight and descent for rational length seven -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem square_mod_eight (x : ℤ) :
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) ∧ (x^2 % 8 = 1 ↔ ¬ 2 ∣ x) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := by rw [sq,sq,Int.mul_emod]
  rw [h]
  have hl := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  interval_cases hv : x % 8 <;> norm_num <;> omega

theorem seven_local (x y z : ℤ) (s : ℕ) (h : x^2+y^2+z^2=7*(s:ℤ)^2) :
    (2:ℤ) ∣ x ∧ (2:ℤ) ∣ y ∧ (2:ℤ) ∣ z ∧ 2 ∣ s := by
  have h₁ := square_mod_eight x
  have h₂ := square_mod_eight y
  have h₃ := square_mod_eight z
  have h₄ := square_mod_eight s
  omega

theorem no_seven (u v w : ℚ) : u^2+v^2+w^2 ≠ 7 := by
  intro he
  obtain ⟨s,x,y,z,hs,h,_⟩ := Factor.clear_three 7 (by simpa using he)
  exact Factor.square_descent (p:=2) (c:=7) (by decide)
    (fun a b c d h _ => seven_local a b c d h) s hs x y z (by omega) h

end BoundaryDomains.Bounds.Bag
