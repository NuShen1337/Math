import Theoretical.Foundations.Correction.CoordinateFrame

/-! # A permutation selects the first and the requested nonzero coordinate -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem enumerate_injective : Function.Injective enumerate := by
  decide

theorem index_inj (h : 4 ≤ k+1) (j : Fin k) : Function.Injective (indices h j) := by
  intro a b he
  have hf := (Equiv.swap (Fin.castLE h 1) j.succ).injective he
  exact enumerate_injective (Fin.ext (congrArg (@Fin.val (k+1)) hf))

theorem index_zero (h : 4 ≤ k+1) (j : Fin k) : indices h j (false,false) = 0 := by
  unfold indices
  have he : Fin.castLE h (enumerate (false,false)) = 0 := rfl
  rw [he,Equiv.swap_apply_of_ne_of_ne]
  · exact Fin.ne_of_val_ne (by change (0:ℕ) ≠ 1; decide)
  · exact Ne.symm (Fin.succ_ne_zero j)

theorem index_succ (h : 4 ≤ k+1) (j : Fin k) : indices h j (true,false) = j.succ :=
  Equiv.swap_apply_left _ _

end BoundaryDomains.Correction
