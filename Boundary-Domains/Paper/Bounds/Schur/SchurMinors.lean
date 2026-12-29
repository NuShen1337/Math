import Theoretical.Bounds.Schur.NestedDeterminant

/-! # The bordered minor formula at every intermediate step -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {H : Matrix V V ℂ} {xs : List V}

theorem sweep_ratio (h : (pack M).IsHermitian) (xs : List V) (i j : V) :
    let ps := pivots M xs
    ps.length ≤ xs.length ∧ (principal (pack M) ps).det ≠ 0 ∧
      pack (sweep M xs) i j =
        (bordered (pack M) ps i j).det / (principal (pack M) ps).det := by
  obtain ⟨hd,he⟩ := sweep_identity h xs
  refine ⟨pivots_length M xs,hd,?_⟩
  rw [he,border_one hd,mul_div_cancel_left₀ _ hd]

end BoundaryDomains.Bounds.Schur
