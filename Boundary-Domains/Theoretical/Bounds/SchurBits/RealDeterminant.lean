import Theoretical.Bounds.SchurBits.ClearedMinor
import Statement.Bounds.Schur.BorderData

/-! # The pivot denominator is a nonzero real integer after clearing -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

variable {xs : List V}

theorem principal_size (hd : (principal (pack M) xs).det ≠ 0) :
    xs.length ≤ Fintype.card V := by
  have inj : Function.Injective xs.get := by
    intro i j hij
    by_contra hne
    apply hd
    apply Matrix.det_zero_of_row_eq hne
    exact funext fun k => congrArg (fun x => pack M x (xs.get k)) hij
  simpa using Fintype.card_le_of_injective xs.get inj

theorem principal_image (h : (pack M).IsHermitian) (xs : List V) :
    (((integral M).submatrix xs.get xs.get).det.re : ℂ) =
      (common M:ℂ)^xs.length * (principal (pack M) xs).det := by
  let Y := ((integral M).submatrix xs.get xs.get).det
  have hm : GaussianInt.toComplex Y =
      (common M:ℂ)^xs.length * (principal (pack M) xs).det := by
    simpa [principal,Y] using minor_image M xs.get xs.get
  have hd : star (principal (pack M) xs).det = (principal (pack M) xs).det := by
    rw [← Matrix.det_conjTranspose]
    exact congrArg Matrix.det (h.submatrix xs.get)
  have hz : (GaussianInt.toComplex Y).im = 0 := by
    rw [← Complex.conj_eq_iff_im,hm,map_mul,map_pow,map_natCast]
    change _ * star (principal (pack M) xs).det = _
    rw [hd]
  rw [← hm]
  exact Complex.ext (by rw [Complex.intCast_re,(integer_parts Y).1])
    (by rw [Complex.intCast_im,hz])

theorem clearing_ratio (h : (pack M).IsHermitian) (hd : (principal (pack M) xs).det ≠ 0)
    (i j : V) :
    let Z := ((integral M).submatrix (i::xs).get (j::xs).get).det
    let Y := ((integral M).submatrix xs.get xs.get).det
    let b := (common M:ℤ) * Y.re
    b ≠ 0 ∧ (bordered (pack M) xs i j).det / (principal (pack M) xs).det =
      GaussianInt.toComplex Z / (b:ℂ) := by
  have hc : (common M:ℂ) ≠ 0 := by exact_mod_cast (common_pos M).ne'
  have hd' : (((common M:ℤ) * ((integral M).submatrix xs.get xs.get).det.re:ℤ):ℂ) =
      (common M:ℂ)^(xs.length+1) * (principal (pack M) xs).det := by
    rw [Int.cast_mul,Int.cast_natCast,principal_image h,pow_succ',mul_assoc]
  dsimp only
  constructor
  · have hne := hd'.trans_ne (mul_ne_zero (pow_ne_zero _ hc) hd)
    exact_mod_cast hne
  · rw [hd',minor_image,Fintype.card_fin]
    exact (mul_div_mul_left (bordered (pack M) xs i j).det (principal (pack M) xs).det
      (pow_ne_zero (xs.length+1) hc)).symm

end BoundaryDomains.Bounds.Schur
