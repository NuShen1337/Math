import Statement.Bounds.Schur.ComplexRows
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The principal pivot matrix and the entries left after a block elimination -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

def principal (H : Matrix V V ℂ) (xs : List V) :=
  H.submatrix xs.get xs.get

def bordered (H : Matrix V V ℂ) (xs : List V) (i j : V) :=
  H.submatrix (i::xs).get (j::xs).get

def residual (H : Matrix V V ℂ) (xs : List V) : Matrix V V ℂ :=
  H - H.submatrix id xs.get * (principal H xs)⁻¹ * H.submatrix xs.get id

def prepend (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n+1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (.inr 0) Sum.inl
  left_inv := by
    rintro (i|j)
    · simp
    · fin_cases j
      rfl
  right_inv := by
    intro i
    cases i using Fin.cases <;> simp

def prependPair (n : ℕ) : Fin n ⊕ Fin 2 ≃ Fin (n+2) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (finSumFinEquiv (m := 1) (n := 1)).symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (prepend n) (Equiv.refl _)).trans (prepend (n+1))))

end BoundaryDomains.Bounds.Schur
