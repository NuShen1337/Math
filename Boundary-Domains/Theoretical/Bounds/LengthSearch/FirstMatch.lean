import Statement.Bounds.LengthSearch.RationalTrials

/-! # Exhaustiveness and the first accepted vector -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix

variable {d n : ℕ} {M : Block ℚ d d} {a : ℚ}

theorem enumeration_complete (x : Fin d → ℚ) : lengthTrial d (Encodable.encode x) = x := by
  simp [lengthTrial]

theorem succeeds_of_value (x : Fin d → ℚ) (hx : formValue M x = a) :
    ∃ n, findsLength M a n = true :=
  ⟨Encodable.encode x,by simp [findsLength,enumeration_complete,hx]⟩

theorem first_match (h : ∃ n, findsLength M a n = true) :
    formValue M (findCoordinates M a h) = a ∧
      ∀ n < Nat.find h, findsLength M a n = false := by
  refine ⟨of_decide_eq_true (Nat.find_spec h),fun n hn => ?_⟩
  exact Bool.eq_false_iff.mpr (Nat.find_min h hn)

end BoundaryDomains.Bounds.Bag
