import Theoretical.Foundations.Scales.SmallScale
import Theoretical.Foundations.Scales.ThreeSquares
import Theoretical.Foundations.Scales.CancelScale

/-! # Cancelling scaled orthogonal summands -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem gaussian_even (hc : 0 < c) (ho : ∀ x y : ℚ, x^2+y^2 ≠ c)
    (hs : HasScale .gaussian c d) : 2 ∣ d := by
  by_contra hh
  have h : HasScale .gaussian c (d % 2) := scale_mod hc hs
  rw [show d % 2 = 1 by omega] at h
  obtain ⟨x,y,he⟩ := gaussian_one h
  exact ho x y he

theorem rational_four (hc : 0 < c) (ho : ∀ x y : ℚ, x^2+y^2 ≠ c)
    (hs : HasScale .rational c d) : 4 ∣ d := by
  have hh := gaussian_even hc ho (gaussian_of_rational hs)
  by_contra hn
  have h : HasScale .rational c (d % 4) := scale_mod hc hs
  rw [show d % 4 = 2 by omega] at h
  obtain ⟨x,y,he⟩ := rational_two h
  exact ho x y he

end BoundaryDomains.Factor
