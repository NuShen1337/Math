import Theoretical.Bounds.Schur.StageUpdate

/-! # Changing a single coordinate of a Hermitian quadratic form -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

theorem quad_nonneg (h : H.IsHermitian) :
    H.PosSemidef ↔ ∀ x, 0 ≤ quad H x := by
  rw [posSemidef_iff_dotProduct_mulVec,and_iff_right h]
  exact forall_congr' fun x => Complex.nonneg_iff.trans
    (and_iff_left (show 0 = (star x ⬝ᵥ H *ᵥ x).im from
      (h.im_star_dotProduct_mulVec_self x).symm))

variable [DecidableEq V]

theorem quad_unit (H : Matrix V V ℂ) (k : V) :
    quad H (Pi.single k 1) = (H k k).re := by
  rw [quad,Pi.star_single,star_one,Matrix.mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem quad_shift (h : H.IsHermitian) (k : V) (x : V → ℂ) (z : ℂ) :
    quad H (x + Pi.single k z) =
      quad H x + 2 * (star ((H *ᵥ x) k) * z).re + (star z * (H k k * z)).re := by
  have hh : star x ⬝ᵥ H *ᵥ Pi.single k z = star ((H *ᵥ x) k) * z := by
    have hv := Matrix.star_mulVec H x
    rw [h.eq] at hv
    rw [dotProduct_mulVec,dotProduct_single,← hv]
    rfl
  have hh' : (star z * (H *ᵥ x) k).re = (star ((H *ᵥ x) k) * z).re := by
    rw [show star ((H *ᵥ x) k) * z = star (star z * (H *ᵥ x) k) by
      rw [star_mul,star_star]]
    simp
  rw [quad,star_add,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    hh,Pi.star_single,single_dotProduct,single_dotProduct,Matrix.mulVec_single]
  change (star x ⬝ᵥ H *ᵥ x + star ((H *ᵥ x) k) * z +
    (star z * (H *ᵥ x) k + star z * (H k k * z))).re = _
  simp only [Complex.add_re,hh',quad]
  ring

end BoundaryDomains.Bounds.Schur
