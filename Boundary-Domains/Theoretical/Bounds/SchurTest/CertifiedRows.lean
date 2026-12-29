import Theoretical.Bounds.SchurTest.PivotFailure
import Theoretical.Bounds.Schur.RowHistory

/-! # A successful pass leaves precisely zero in every inspected row -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem zero_preserved (h : (pack M).IsHermitian) (hz : ∀ j, pack M i j = 0)
    (xs : List V) : ∀ j, pack (sweep M xs) i j = 0 := by
  induction xs generalizing M with
  | nil => exact hz
  | cons k xs ih =>
    apply ih (step_hermitian h k)
    intro j
    rw [packed_step h,hz,hz,zero_mul,zero_div,sub_zero]

variable [Fintype V]

theorem row_eliminated (h : (pack M).IsHermitian) (hk : gate M k = true) :
    ∀ j, pack (step M k) k j = 0 := by
  intro j
  rw [packed_step h]
  by_cases ha : M.1 k k = 0
  · rw [((gate_iff M k).mp hk).2 ha j,mul_zero,zero_div,sub_zero]
  · have hz : pack M k k ≠ 0 := by rw [packed_diagonal h]; exact_mod_cast ha
    rw [mul_div_cancel_left₀ _ hz,sub_self]

theorem inspected_zero (h : (pack M).IsHermitian) {xs : List V} (hh : inspect M xs = true) :
    ∀ i ∈ xs, ∀ j, pack (sweep M xs) i j = 0 := by
  induction xs generalizing M with
  | nil => simp
  | cons k xs ih =>
    rw [inspect,Bool.and_eq_true] at hh
    intro i hi
    rcases List.mem_cons.mp hi with rfl|he
    · exact zero_preserved (step_hermitian h i) (row_eliminated h hh.1) xs
    · exact ih (step_hermitian h k) hh.2 i he

theorem tail_inspected (M : Data V) (us vs : List V)
    (h : inspect M (us ++ vs) = true) : inspect (sweep M us) vs = true := by
  induction us generalizing M with
  | nil => exact h
  | cons k ks ih =>
    rw [List.cons_append,inspect,Bool.and_eq_true] at h
    exact ih (step M k) h.2

end BoundaryDomains.Bounds.Schur
