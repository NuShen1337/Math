import Theoretical.Quantum.HalfFrequencyEffect

open scoped BigOperators Matrix MatrixOrder ComplexOrder ComplexConjugate

namespace NPOracle.PhaseGram

variable {a : Nat}

private abbrev Rank := Fin (a + 1)
private abbrev Mat := Matrix (Rank (a := a)) (Rank (a := a)) ℂ

private noncomputable def fourierMatrix (m : Nat) : Mat (a := a) :=
  Matrix.of fun i j => fourierVector m j i

private theorem fourier_matrix_unit (m : Nat) : (fourierMatrix m : Mat (a := a))ᴴ * fourierMatrix m = 1 := by
  ext j k
  have h := orthonormal_iff_ite.mp (fourier_orthonormal m) j k
  rw [PiLp.inner_apply] at h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, fourierMatrix, RCLike.inner_apply,
    mul_comm] using h

private theorem fourier_change_entry (m : Nat) (G : Mat (a := a)) (j k : Rank (a := a)) :
    ((fourierMatrix (a := a) m)ᴴ * G * fourierMatrix (a := a) m : Mat (a := a)) j k =
      fourierEntry m j k G := by
  calc
    _ = ∑ i, conj (fourierVector m j i) * ∑ l, G i l * fourierVector m k l := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix, Matrix.of_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      rfl
    _ = _ := by
      have h := fourier_entry_inner m j k G
      rw [PiLp.inner_apply] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

private theorem fourier_change_diag (m : Nat) (G : Mat (a := a)) (hG : G.PosSemidef)
    (hInv : twistedConjugate m G = G) :
    (fourierMatrix m)ᴴ * G * fourierMatrix m =
      Matrix.diagonal (fun j => ((fourierEntry m j j G).re : ℂ)) := by
  let A := (fourierMatrix m)ᴴ * G * fourierMatrix m
  have hA : A.PosSemidef := hG.conjTranspose_mul_mul_same _
  ext j k
  rw [fourier_change_entry, Matrix.diagonal_apply]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left (show j = j from rfl)]
    have hj := hA.isHermitian.apply j j
    have hi : (A j j).im = 0 := by
      have hz := congrArg Complex.im hj
      simp only [Complex.star_def, Complex.conj_im] at hz
      linarith only [hz]
    change fourierEntry m j j G = ((fourierEntry m j j G).re : ℂ)
    rw [← fourier_change_entry]
    exact Complex.ext rfl hi
  · simp only [ite_eq_right h]
    exact fourier_entry_off_diagonal m j k h G hInv

private theorem diagonal_spectrum_nonnegative (m : Nat) (G : Mat (a := a)) (hG : G.PosSemidef) :
    ∀ j, 0 ≤ (fourierEntry m j j G).re := by
  intro j
  let A := (fourierMatrix m)ᴴ * G * fourierMatrix m
  have hA : A.PosSemidef := hG.conjTranspose_mul_mul_same _
  rw [← fourier_change_entry]
  exact (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1

private def parityDiag (a : Nat) : Mat (a := a) :=
  Matrix.diagonal (fun i => (sign (parityLabel i) : ℂ))

private theorem parity_fourier_swap (m : Nat) (heven : (a + 1) % 2 = 0) :
    (fourierMatrix m)ᴴ * parityDiag a * fourierMatrix m = halfFrequencySwap a := by
  have hParity : parityDiag a * fourierMatrix m = fourierMatrix m * halfFrequencySwap a := by
    ext i j
    rw [parityDiag, Matrix.diagonal_mul, Matrix.mul_apply]
    have hswap (k : Rank (a := a)) : j = oppositeFrequency k ↔ k = oppositeFrequency j := by
      constructor <;> intro h <;> rw [h, opposite_frequency_involutive heven]
    simp only [halfFrequencySwap, Matrix.of_apply, hswap, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, fourierMatrix]
    have h := congrArg (fun x : EuclideanSpace ℂ (Rank (a := a)) => x i) (parity_fourier_pair m j heven)
    exact h.symm
  rw [Matrix.mul_assoc, hParity, ← Matrix.mul_assoc, fourier_matrix_unit, Matrix.one_mul]

/-- The alternating square-root operator of a twisted-invariant PSD Gram is
the weighted half-frequency swap in the common Fourier basis. -/
theorem fourier_half_operator_conjugate (m : Nat) (heven : (a + 1) % 2 = 0)
    (G : Mat (a := a)) (hG : G.PosSemidef) (hInv : twistedConjugate m G = G) :
    ∃ U : Mat (a := a), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * (CFC.sqrt G * Matrix.diagonal (fun i => (sign (parityLabel i) : ℂ)) * CFC.sqrt G) * U =
        halfFrequencyOperator (fun j => (fourierEntry m j j G).re) := by
  let U : Mat (a := a) := fourierMatrix m
  let spectrum (j : Rank (a := a)) := (fourierEntry m j j G).re
  let D := Matrix.diagonal (fun j => (Real.sqrt (spectrum j) : ℂ))
  let S := U * D * Uᴴ
  have hn : ∀ j, 0 ≤ spectrum j := diagonal_spectrum_nonnegative m G hG
  have hU : Uᴴ * U = 1 := fourier_matrix_unit m
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hS : S.PosSemidef := by
    have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun j => by
      exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
    exact hD.mul_mul_conjTranspose_same U
  have hDsq : D * D = Matrix.diagonal (fun j => (spectrum j : ℂ)) := by
    change Matrix.diagonal (fun j => (Real.sqrt (spectrum j) : ℂ)) *
      Matrix.diagonal (fun j => (Real.sqrt (spectrum j) : ℂ)) = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hn j)]
  have hSsq : S * S = G := by
    calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U D D]
      _ = U * (Uᴴ * G * U) * Uᴴ := by rw [hDsq, fourier_change_diag m G hG hInv]
      _ = (U * Uᴴ) * G * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  have hroot : CFC.sqrt G = S := CFC.sqrt_unique hSsq (Matrix.nonneg_iff_posSemidef.mpr hS)
  refine ⟨U, hU, hU', ?_⟩
  rw [hroot]
  calc
    _ = (Uᴴ * U) * D * (Uᴴ * parityDiag a * U) * D * (Uᴴ * U) := by simp only [S, parityDiag, Matrix.mul_assoc]
    _ = D * halfFrequencySwap a * D := by
      rw [hU, Matrix.one_mul, Matrix.mul_one]
      exact congrArg (fun M => D * M * D) (parity_fourier_swap m heven)
    _ = _ := sqrt_diagonal_swap_operator spectrum hn

end NPOracle.PhaseGram
