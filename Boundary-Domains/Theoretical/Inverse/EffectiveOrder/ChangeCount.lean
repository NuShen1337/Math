import Statement.Inverse.EffectiveOrder.DecideRuns

/-! # Tests on names detect exactly the constant intervals -/

namespace BoundaryDomains.Short

variable {V : Type} [DecidableEq V]

theorem runChanges_eq : ∀ l : List (Duo V), runChanges l = changes l
  | [] => rfl
  | [_] => rfl
  | a::b::l => by
    rw [runChanges, changes, runChanges_eq (b::l)]
    by_cases h : a=b <;> simp [h]

theorem runTree_eq (n : ℕ) (l : List (Duo V)) : runTree n l = compactTree n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [runTree, compactTree, runChanges_eq]
    split
    · rfl
    · rw [ih, ih]

end BoundaryDomains.Short
