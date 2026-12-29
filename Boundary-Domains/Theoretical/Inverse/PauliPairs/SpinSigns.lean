import Theoretical.Inverse.PauliPairs.SpinWords
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Rational generators of the required order -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

variable [Fintype V]

theorem diag_sign (i : V) : Symmetry 1 (diag i) := by
  apply sign_of_square
  · ext x y
    by_cases h : x = y
    · subst y
      simp [diag,phase_star]
    · simp [diag,h,Ne.symm h]
  · rw [diag,diagonal_mul_diagonal]
    simp only [phase_square,diagonal_one]

theorem move_sign (i : V) : Symmetry 1 (move i) := by
  apply sign_of_square
  · ext x y
    simp only [conjTranspose_apply,move,of_apply,change_iff i y x]
    split <;> simp
  · ext x y
    rw [move_apply]
    simp [move,change_twice,Matrix.one_apply]

theorem generators_sign (a : V × Bool) : Symmetry 1 (generators a) := by
  unfold generators
  split
  · exact move_sign _
  · exact diag_sign _

theorem generators_entries (F : Coeff) (a : V × Bool) : Entries F (generators a) := by
  intro i j
  rw [generators]
  split
  · simp only [move,of_apply]
    split
    · exact F.one
    · exact F.zero
  · simp only [diag,diagonal_apply,phase]
    split
    · split
      · exact Coeff.neg F.one
      · exact F.one
    · exact F.zero

theorem move_move (i j : V) : move i * move j = move j * move i := by
  ext x y
  rw [move_apply,move_apply]
  simp only [move,of_apply,change_commute i j]

theorem diag_diag (i j : V) : diag i * diag j = diag j * diag i := by
  rw [diag,diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem move_diag (i j : V) :
    move i * diag j = phase (decide (i = j)) • (diag j * move i) := by
  ext x y
  rw [move_apply,Matrix.smul_apply,move_right]
  have em : change i x = y ↔ x = change i y := (change_iff i x y).trans eq_comm
  simp only [diag,diagonal_apply,em,smul_eq_mul]
  split
  · rw [bit_change]
    by_cases he : i = j
    · cases bit j x <;> simp [he,phase]
    · simp [he,phase]
  · simp

end BoundaryDomains.Pauli
