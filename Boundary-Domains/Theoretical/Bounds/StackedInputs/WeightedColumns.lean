import Statement.Bounds.StackedInputs.ColumnPairs

/-! # The integral splittings for disjoint copies of the vector (1,2) -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

variable {a b : Fin r → Fin d}

theorem left_pick (a : Fin r → Fin d) (U : Block ℤ d r) (i j : Fin r) :
    ((pick a)ᵀ * U) i j = U (a i) j := by
  simp [Matrix.mul_apply,pick,ite_mul]

theorem first_coordinates (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j)
    (i j : Fin r) : columns a b (a i) j = if i = j then 1 else 0 := by
  simp [columns,pick,ha.eq_iff,hab i j]

theorem first_split (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) :
    (pick a)ᵀ * columns a b = 1 := by
  ext i j
  rw [left_pick,first_coordinates ha hab,Matrix.one_apply]

theorem paired_inner (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) :
    (columns a b)ᵀ * columns a b = (5:ℤ) • (1 : Block ℤ r r) := by
  have hh : (pick b)ᵀ * columns a b = (2:ℤ) • (1 : Block ℤ r r) := by
    ext i j
    rw [left_pick]
    simp [columns,pick,hb.eq_iff,(hab j i).symm,Matrix.one_apply]
  rw [show (columns a b)ᵀ = (pick a)ᵀ + (2:ℤ) • (pick b)ᵀ by
    rw [columns,transpose_add,transpose_smul],Matrix.add_mul,Matrix.smul_mul,
    first_split ha hab,hh,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem leading_entry (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j)
    (i : Fin r) : (columns a b * (columns a b)ᵀ) (a i) (a i) = 1 := by
  simp [Matrix.mul_apply,first_coordinates ha hab]

end BoundaryDomains.Bounds.LocalIndex
