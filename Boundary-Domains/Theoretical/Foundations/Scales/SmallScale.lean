import Statement.Foundations.Scales.ScaleData
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # A first column over the two rational fields in orders one and two -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem scale_column {T : Square d} (h : Tᴴ*T = (c:ℂ) • (1 : Square d)) (i : Fin d) :
    (∑ j, star (T j i) * T j i) = (c:ℂ) := by
  simpa only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,one_apply_eq,
    smul_eq_mul,mul_one] using congrFun (congrFun h i) i

theorem gaussian_modulus (a b : ℚ) :
    star ((a:ℂ) + (b:ℂ)*Complex.I) * ((a:ℂ) + (b:ℂ)*Complex.I) =
      ((a^2+b^2:ℚ):ℂ) := by
  apply Complex.ext <;> simp [sq]
  ring

theorem gaussian_one (hs : HasScale .gaussian c 1) :
    ∃ x y : ℚ, x^2+y^2 = c := by
  obtain ⟨T,hT,h⟩ := hs
  obtain ⟨x,y,he⟩ := hT 0 0
  have hh := scale_column h 0
  rw [Fin.sum_univ_one,he,gaussian_modulus] at hh
  exact ⟨x,y,by exact_mod_cast hh⟩

theorem rational_two (hs : HasScale .rational c 2) :
    ∃ x y : ℚ, x^2+y^2 = c := by
  obtain ⟨T,hT,h⟩ := hs
  obtain ⟨x,hx⟩ := hT 0 0
  obtain ⟨y,hy⟩ := hT 1 0
  have hh := scale_column h 0
  rw [Fin.sum_univ_two,hx,hy,star_ratCast,star_ratCast,← sq,← sq] at hh
  exact ⟨x,y,by exact_mod_cast hh⟩

theorem gaussian_of_rational (h : HasScale .rational c d) : HasScale .gaussian c d := by
  obtain ⟨T,hT,he⟩ := h
  refine ⟨T,fun i j => ?_,he⟩
  obtain ⟨x,hx⟩ := hT i j
  rw [hx]
  exact Coeff.gaussian.rational_scalar x

end BoundaryDomains.Factor
