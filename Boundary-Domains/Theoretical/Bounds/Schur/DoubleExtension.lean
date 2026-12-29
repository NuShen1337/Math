import Theoretical.Bounds.Schur.BorderFormula

/-! # A two-row border computes the next scalar elimination -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {H : Matrix V V ℂ} {xs : List V}

theorem list_pair (xs : List V) (k i : V) :
    (i::k::xs).get ∘ prependPair xs.length = Sum.elim xs.get ![k,i] := by
  funext x
  rcases x with a|a
  · rfl
  · fin_cases a <;> rfl

theorem border_two (hh : (principal H xs).det ≠ 0) (k i j : V) :
    (bordered H (k::xs) i j).det = (principal H xs).det *
      (residual H xs k k * residual H xs i j -
        residual H xs k j * residual H xs i k) := by
  rw [bordered,← Matrix.det_submatrix_equiv_self (prependPair xs.length),
    Matrix.submatrix_submatrix,list_pair,list_pair,border_factor hh,Matrix.det_fin_two]
  rfl

theorem new_pivot (hh : (principal H xs).det ≠ 0) (hk : residual H xs k k ≠ 0) :
    (principal H (k::xs)).det ≠ 0 := by
  change (bordered H xs k k).det ≠ 0
  rw [border_one hh]
  exact mul_ne_zero hh hk

theorem residual_step (hh : (principal H xs).det ≠ 0) (hk : residual H xs k k ≠ 0)
    (i j : V) :
    residual H (k::xs) i j =
      residual H xs i j - residual H xs i k * residual H xs k j / residual H xs k k := by
  have he := (border_one (new_pivot hh hk) i j).symm.trans (border_two hh k i j)
  change (bordered H xs k k).det * _ = _ at he
  rw [border_one hh,mul_assoc] at he
  have h := mul_left_cancel₀ hh he
  apply mul_left_cancel₀ hk
  rw [h,mul_sub,mul_div_cancel₀ _ hk,mul_comm (residual H xs i k)]

end BoundaryDomains.Bounds.Schur
