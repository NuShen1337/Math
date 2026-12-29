import Theoretical.Bounds.Schur.DoubleExtension
import Theoretical.Bounds.Schur.RowHistory

/-! # Every matrix produced by elimination is the residual of its recorded principal block -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {H : Matrix V V ℂ} {xs : List V}

theorem residual_empty (H : Matrix V V ℂ) : residual H [] = H := by
  apply Matrix.ext
  intro i j
  simp [residual]

theorem sweep_identity (h : (pack M).IsHermitian) (xs : List V) :
    (principal (pack M) (pivots M xs)).det ≠ 0 ∧
      pack (sweep M xs) = residual (pack M) (pivots M xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    change (principal (pack M) []).det ≠ 0 ∧ pack M = residual (pack M) []
    have : IsEmpty (Fin ([] : List V).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨by rw [Matrix.det_isEmpty]; exact one_ne_zero,(residual_empty _).symm⟩
  | append_singleton xs k ih =>
    rw [pivots_append,sweep_append]
    change _ ∧ pack (step (sweep M xs) k) = _
    by_cases hk : (sweep M xs).1 k k = 0
    · rw [ite_eq_left hk]
      simpa only [step,hk,↓reduceIte] using ih
    · rw [ite_eq_right hk]
      have hz : residual (pack M) (pivots M xs) k k ≠ 0 := by
        rw [← ih.2,packed_diagonal (sweep_hermitian h xs)]
        exact_mod_cast hk
      refine ⟨new_pivot ih.1 hz,?_⟩
      apply Matrix.ext
      intro i j
      rw [packed_step (sweep_hermitian h xs),ih.2,residual_step ih.1 hz]

end BoundaryDomains.Bounds.Schur
