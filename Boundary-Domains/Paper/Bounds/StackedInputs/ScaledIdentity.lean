import Paper.Bounds.StackedInputs.SharedLattice

/-! # The cost of repeated division by a prime -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem reciprocal_display (hd : 0 < d) {c : ℕ} (hc : 0 < c) :
    let M := (c:ℚ)⁻¹ • (1 : Block ℚ d d)
    M.den = c ∧ M.num = 1 := by
  let M := (c:ℚ)⁻¹ • (1 : Block ℚ d d)
  have hi : ((c:ℚ)⁻¹).den = c := by
    rw [Rat.den_inv_of_ne_zero (by positivity)]
    simp
  have h : M.den = c := by
    apply Nat.dvd_antisymm
    · apply Matrix.den_dvd_iff.mpr
      intro i j
      by_cases he : i = j <;> simp [M,he,hi]
    · let i : Fin d := ⟨0,hd⟩
      simpa [M,hi] using Matrix.den_dvd_iff.mp (dvd_refl M.den) i i
  refine ⟨h,?_⟩
  change M.num = _
  ext i j
  have hm := M.num_div_den i j
  rw [h] at hm
  by_cases he : i = j
  · subst j
    simpa [M,← one_div,div_left_inj' (by positivity : (c:ℚ) ≠ 0)] using hm
  · simpa [M,Matrix.one_apply,he,div_eq_zero_iff,hc.ne'] using hm

theorem scalar_cost (p : ℕ) [hp : Fact p.Prime] (hd : 0 < d) (j : ℕ) :
    length (((p:ℚ)⁻¹ • (1 : Block ℚ d d))^j) p = d*j := by
  let M := (((p^j:ℕ):ℚ)⁻¹ • (1 : Block ℚ d d))
  rw [smul_pow,one_pow,inv_pow,← Nat.cast_pow]
  have h : M.den = p^j ∧ M.num = 1 := reciprocal_display hd (pow_pos hp.out.pos j)
  let D : Factors M.num d := {
    left := 1
    right := 1
    read := 1
    put := 1
    pivot := fun _ => 1
    nonzero := fun _ => one_ne_zero
    left_inv := Matrix.one_mul _
    right_inv := Matrix.one_mul _
    recover := by rw [h.2,diagonal_one,Matrix.one_mul,Matrix.one_mul] }
  rw [index_log D]
  simp [poleSum,pole,D,h.1,Nat.factorization_pow,hp.out.factorization_self]

end BoundaryDomains.Bounds.LocalIndex
