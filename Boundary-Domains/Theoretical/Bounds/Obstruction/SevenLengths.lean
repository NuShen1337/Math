import Statement.Bounds.GramTree.GramTreeData
import Theoretical.Bounds.Obstruction.LocalSeven
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # The minimum number of coordinates of a vector of squared length seven -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem three_coordinates (hx : Coeff.rational.admits x) (hy : Coeff.rational.admits y)
    (hz : Coeff.rational.admits z) : star x*x+star y*y+star z*z ≠ 7 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨w,rfl⟩ := hz
  simpa only [Complex.star_def,map_ratCast,← pow_two] using
    (show (u:ℂ)^2+(v:ℂ)^2+(w:ℂ)^2 ≠ 7 by exact_mod_cast no_seven u v w)

theorem single_coordinate (hx : Coeff.gaussian.admits x) : star x*x ≠ 7 := by
  obtain ⟨u,v,rfl⟩ := hx
  have h := three_coordinates (Coeff.rational.rational_scalar u)
    (Coeff.rational.rational_scalar v) Coeff.rational.zero
  simp only [Complex.star_def,map_zero,mul_zero,add_zero,map_ratCast,map_add,map_mul,
    Complex.conj_I] at h ⊢
  convert h using 2
  ring_nf
  simp [Complex.I_sq]

theorem length_seven (hf : Entries F U) (hm : Uᴴ*U = (7:ℂ) • (1 : Square 1)) :
    extra F < d := by
  have h : (∑ i, star (U i 0)*U i 0) = 7 := by
    simpa only [mul_apply,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,one_apply_eq,
      mul_one] using congrArg (fun A : Square 1 => A 0 0) hm
  by_contra! he
  cases F <;> simp only [extra] at he
  · interval_cases d
    · norm_num at h
    · apply three_coordinates (hf 0 0) Coeff.rational.zero Coeff.rational.zero
      simpa using h
    · apply three_coordinates (hf 0 0) (hf 1 0) Coeff.rational.zero
      simpa [Fin.sum_univ_succ] using h
    · apply three_coordinates (hf 0 0) (hf 1 0) (hf 2 0)
      simpa [Fin.sum_univ_succ,add_assoc] using h
  · interval_cases d
    · norm_num at h
    apply single_coordinate (hf 0 0)
    simpa using h
  all_goals obtain rfl := Nat.eq_zero_of_le_zero he; norm_num at h

end BoundaryDomains.Bounds.Bag
