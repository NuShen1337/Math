import Theoretical.Bounds.LengthSearch.FirstMatch
import Theoretical.Bounds.LengthSearch.RepresentLength

/-! # Termination of the rational search with no assumption on denominators -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix

variable {d n : ℕ} {M : Block ℚ d d} {a : ℚ}

theorem coordinate_search (meyer : MeyerDiagonal) (hd : 4 ≤ d)
    (hp : ∀ x : Fin d → ℚ, x ≠ 0 → 0 < formValue M x) (ha : 0 < a) :
    ∃ h : ∃ n, findsLength M a n = true,
      formValue M (findCoordinates M a h) = a ∧
      ∀ n < Nat.find h, findsLength M a n = false := by
  obtain ⟨x,hx⟩ := represent_length meyer hd hp ha
  have h := succeeds_of_value x hx
  exact ⟨h,first_match h⟩

end BoundaryDomains.Bounds.Bag
