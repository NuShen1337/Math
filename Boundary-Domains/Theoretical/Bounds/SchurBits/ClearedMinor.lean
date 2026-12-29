import Theoretical.Bounds.SchurBits.GaussianImage
import Theoretical.Bounds.SchurBits.MinorBound

/-! # Gaussian integer minors of the original matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

variable {J : Type} [DecidableEq J] [Fintype J]

theorem minor_image (M : Data V) (a b : J → V) :
    GaussianInt.toComplex ((integral M).submatrix a b).det =
      (common M:ℂ)^Fintype.card J * ((pack M).submatrix a b).det := by
  rw [RingHom.map_det,← Matrix.det_smul]
  apply congrArg Matrix.det
  exact Matrix.ext fun i j => integral_image M (a i) (b j)

theorem minor_norm (M : Data V) (a b : J → V) (hj : Fintype.card J ≤ Fintype.card V + 1) :
    ‖GaussianInt.toComplex ((integral M).submatrix a b).det‖ ≤
      (2:ℝ)^minorExp (Fintype.card V) (inputBits M) := by
  rw [RingHom.map_det]
  exact minor_bound _ hj fun i j => integral_bound M (a i) (b j)

theorem integer_parts (z : GaussianInt) :
    (GaussianInt.toComplex z).re = z.re ∧ (GaussianInt.toComplex z).im = z.im := by
  rw [GaussianInt.toComplex_def']
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im,Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,zero_add,
    add_zero,mul_one,and_self]

theorem component_bound {z : GaussianInt} {L : ℕ}
    (hz : ‖GaussianInt.toComplex z‖ ≤ (2:ℝ)^L) :
    z.re.natAbs ≤ 2^L ∧ z.im.natAbs ≤ 2^L := by
  have hr := (Complex.abs_re_le_norm _).trans hz
  have hi := (Complex.abs_im_le_norm _).trans hz
  rw [(integer_parts z).1] at hr
  rw [(integer_parts z).2] at hi
  constructor
  · rw [← natAbs_real] at hr
    exact_mod_cast hr
  · rw [← natAbs_real] at hi
    exact_mod_cast hi

end BoundaryDomains.Bounds.Schur
