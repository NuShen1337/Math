import Theoretical.Foundations.Scales.ClearSquares

/-! # The three-square obstruction for the scalar average one eighth -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem square_residue (x : ℤ) :
    ((x^2 % 8 = 0 ∨ x^2 % 8 = 4) ∧ 2 ∣ x) ∨ x^2 % 8 = 1 := by
  have h : x^2 % 8 = (x%8)^2 % 8 := by rw [sq,Int.mul_emod,sq]
  have hh : ∀ y : ℤ, 0 ≤ y → y < 8 →
      ((y^2 % 8 = 0 ∨ y^2 % 8 = 4) ∧ 2 ∣ y) ∨ y^2 % 8 = 1 := by
    intro y hy hu
    interval_cases y <;> decide
  rw [h]
  have he := hh (x%8) (by omega) (by omega)
  omega

theorem local_seven (x y z s : ℤ) (h : x^2+y^2+z^2=63*s^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ s := by
  have hx := square_residue x
  have hy := square_residue y
  have hz := square_residue z
  have hs := square_residue s
  omega

theorem no_sixty_three (x y z : ℚ) : x^2+y^2+z^2 ≠ 63 := by
  intro he
  obtain ⟨s,a,b,w,hs,h,_⟩ := clear_three 63 (z := z) (by simpa using he)
  refine square_descent (p := 2) (by decide) ?_ s hs a b w (by norm_num) h
  intro u v r k hh _
  obtain ⟨hu,hv,hr,hk⟩ := local_seven u v r k (by simpa using hh)
  exact ⟨hu,hv,hr,Int.natCast_dvd_natCast.mp hk⟩

end BoundaryDomains.Factor
