import Theoretical.Bounds.SchurBits.ClearingBound

/-! # Integral entries after clearing real and imaginary denominators -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

theorem integral_image (M : Data V) (i j : V) :
    GaussianInt.toComplex (integral M i j) = (common M:ℂ) * pack M i j := by
  obtain ⟨hr,hi⟩ := common_dvd M i j
  simp only [integral,of_apply,GaussianInt.toComplex_def',numerator_image hr,numerator_image hi,
    pack,mul_add,mul_assoc]

theorem gaussian_bound (z : GaussianInt) {L : ℕ}
    (hr : z.re.natAbs ≤ 2^L) (hi : z.im.natAbs ≤ 2^L) :
    ‖GaussianInt.toComplex z‖ ≤ (2:ℝ)^(L+1) := by
  rw [GaussianInt.toComplex_def',pow_succ,mul_two]
  refine (norm_add_le _ _).trans (add_le_add (complex_bound hr) ?_)
  rw [norm_mul,Complex.norm_I,mul_one]
  exact complex_bound hi

theorem integral_bound (M : Data V) (i j : V) :
    ‖GaussianInt.toComplex (integral M i j)‖ ≤
      (2:ℝ)^entryExp (Fintype.card V) (inputBits M) := by
  obtain ⟨hr,hi⟩ := input_width M i j
  exact gaussian_bound _ (numerator_bound hr (common_bound M))
    (numerator_bound hi (common_bound M))

end BoundaryDomains.Bounds.Schur
