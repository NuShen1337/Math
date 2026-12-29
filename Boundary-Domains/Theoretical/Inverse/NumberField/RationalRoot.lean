import Theoretical.Inverse.NumberField.RationalChar

/-! # Real zeros of a rational characteristic polynomial -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

variable {p : ℚ[X]}

theorem char_root_iff (hm : M.IsHermitian) (hp : p.map (algebraMap ℚ ℂ) = M.charpoly)
    (x : ℝ) :
    aeval x p = 0 ↔ ∃ i, x = hm.eigenvalues i := by
  have he : (aeval x p : ℂ) = aeval (x:ℂ) p := (aeval_algebraMap_apply ℂ x p).symm
  rw [← Complex.ofReal_eq_zero,he,← eval_map_algebraMap,hp,hm.charpoly_eq,
    eval_prod,prod_eq_zero_iff]
  simp [sub_eq_zero]

end BoundaryDomains.Factor
