import Statement.Bounds.StackedInputs.ColumnPairs

/-! # Recovering the common denominator and integer numerator -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

variable {N : Block ℤ d d}

theorem fifth_den {i : Fin d} (he : N i i = 1) : (fifths N).den = 5 := by
  apply Nat.dvd_antisymm
  · apply Matrix.den_dvd_iff.mpr
    intro a b
    apply Int.natCast_dvd_natCast.mp
    simpa [fifths,Rat.divInt_eq_div] using Rat.den_dvd (N a b) 5
  · have h := Matrix.den_dvd_iff.mp (dvd_refl (fifths N).den) i i
    rw [show (fifths N) i i = 1/5 by simp [fifths,he]] at h
    rw [one_div,Rat.den_inv_of_ne_zero (by norm_num)] at h
    norm_num at h
    exact h

theorem fifth_num {i : Fin d} (he : N i i = 1) : (fifths N).num = N := by
  ext a b
  have h := (fifths N).num_div_den a b
  rw [fifth_den he] at h
  change ((fifths N).num a b : ℚ) / ((5:ℕ):ℚ) = (N a b:ℚ)/5 at h
  norm_num at h
  exact h

theorem fifth_projection (hh : Nᵀ = N) (he : N*N = (5:ℤ) • N) :
    (fifths N)ᵀ = fifths N ∧ fifths N * fifths N = fifths N := by
  constructor
  · ext i j
    simp only [fifths,transpose_apply,Matrix.of_apply]
    rw [show N j i = N i j from congrFun (congrFun hh i) j]
  · ext i j
    simp only [fifths,Matrix.mul_apply,Matrix.of_apply,div_mul_div_comm,← Finset.sum_div,
      ← Int.cast_mul,← Int.cast_sum]
    rw [← Matrix.mul_apply,he,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]
    norm_num
    ring

end BoundaryDomains.Bounds.LocalIndex
