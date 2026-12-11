import Theoretical.Quantum.HalfFrequencyEffectModel
import Theoretical.Quantum.TwistedSpectrumMass
import Theoretical.Quantum.GramRealization

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace NPOracle.PhaseGram

variable {a : Nat}

private theorem opposite_ne_self (heven : (a + 1) % 2 = 0) (j : Fin (a + 1)) :
    oppositeFrequency j ≠ j := by
  intro h
  have hv : (j.val + (a + 1) / 2) % (a + 1) = j.val := congrArg Fin.val h
  have hj := j.isLt
  by_cases hl : j.val + (a + 1) / 2 < a + 1
  · rw [Nat.mod_eq_of_lt hl] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem swap_hermitian (heven : (a + 1) % 2 = 0) :
    (halfFrequencySwap a)ᴴ = halfFrequencySwap a := by
  ext i j
  have h : i = oppositeFrequency j ↔ j = oppositeFrequency i := by
    constructor <;> intro he <;> rw [he, opposite_frequency_involutive heven]
  simp [halfFrequencySwap, Matrix.conjTranspose_apply, h]

private theorem swap_squared (heven : (a + 1) % 2 = 0) :
    halfFrequencySwap a * halfFrequencySwap a = 1 := by
  ext i j
  simp only [Matrix.mul_apply, halfFrequencySwap, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, opposite_frequency_involutive heven i, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem twice_re_le_diagonals {M : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ}
    (hM : M.PosSemidef) (i j : Fin (a + 1)) : 2 * (M i j).re ≤ (M i i).re + (M j j).re := by
  let v := gramColumns M
  have h := sq_nonneg ‖v i - v j‖
  rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  change 0 ≤ (Matrix.gram ℂ v i i).re - 2 * (Matrix.gram ℂ v i j).re + (Matrix.gram ℂ v j j).re at h
  rw [gram_columns _ hM] at h
  linarith only [h]

private theorem diagonals_add_twice_re_nonneg {M : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ}
    (hM : M.PosSemidef) (i j : Fin (a + 1)) : 0 ≤ (M i i).re + 2 * (M i j).re + (M j j).re := by
  let v := gramColumns M
  have h := sq_nonneg ‖v i + v j‖
  rw [norm_add_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  change 0 ≤ (Matrix.gram ℂ v i i).re + 2 * (Matrix.gram ℂ v i j).re + (Matrix.gram ℂ v j j).re at h
  rwa [gram_columns _ hM] at h

private theorem effect_off_diagonal_le {E : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ}
    (hE : PositiveEffect E) {i j : Fin (a + 1)} (hij : i ≠ j) : (E i j).re ≤ 1 / 2 := by
  have h₁ := twice_re_le_diagonals hE.1 i j
  have h₂ := diagonals_add_twice_re_nonneg hE.2 i j
  simp [Matrix.sub_apply, hij, Complex.sub_re] at h₂
  linarith only [h₁, h₂]

private theorem half_projection_psd {J : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ}
    (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    (((2 : ℂ)⁻¹) • (1 + J)).PosSemidef := by
  let E := ((2 : ℂ)⁻¹) • (1 + J)
  have hE : Eᴴ = E := by
    simp [E, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hJ]
  have hsquare : (1 + J) * (1 + J) = (2 : ℂ) • (1 + J) := by
    rw [two_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hJJ]
    abel
  have hprod : Eᴴ * E = E := by
    rw [hE]
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, hsquare, smul_smul]
    norm_num
  change E.PosSemidef
  rw [← hprod]
  exact Matrix.posSemidef_conjTranspose_mul_self E

private theorem swap_effect (heven : (a + 1) % 2 = 0) :
    PositiveEffect (((2 : ℂ)⁻¹) • (1 + halfFrequencySwap a)) := by
  refine ⟨half_projection_psd (swap_hermitian heven) (swap_squared heven), ?_⟩
  have he : (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ) -
      ((2 : ℂ)⁻¹) • (1 + halfFrequencySwap a) = ((2 : ℂ)⁻¹) • (1 + -halfFrequencySwap a) := by
    rw [smul_add, smul_add, smul_neg]
    calc
      _ = 1 - ((2 : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) - ((2 : ℂ)⁻¹) • halfFrequencySwap a := by abel
      _ = _ := by
        have h : (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ) -
            ((2 : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) = ((2 : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) := by
          have hs : (1 - (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
          have hm := congrArg (fun c : ℂ => c • (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ)) hs
          rwa [sub_smul, one_smul] at hm
        rw [h, sub_eq_add_neg]
  rw [he]
  apply half_projection_psd
  · rw [Matrix.conjTranspose_neg, swap_hermitian heven]
  · rw [neg_mul_neg, swap_squared heven]

private theorem trace_half_operator (spectrum : Fin (a + 1) → ℝ)
    (E : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ) :
    (Matrix.trace (E * halfFrequencyOperator spectrum)).re =
      ∑ j, Real.sqrt (spectrum j * spectrum (oppositeFrequency j)) * (E (oppositeFrequency j) j).re := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ l, if l = oppositeFrequency j then Real.sqrt (spectrum j * spectrum l) * (E l j).re else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : l = oppositeFrequency j <;> simp [halfFrequencyOperator, h, Complex.mul_re]
    _ = _ := by simp

theorem sqrt_diagonal_swap_operator (spectrum : Fin (a + 1) → ℝ) (hnonneg : ∀ i, 0 ≤ spectrum i) :
    Matrix.diagonal (fun i => (Real.sqrt (spectrum i) : ℂ)) * halfFrequencySwap a *
      Matrix.diagonal (fun i => (Real.sqrt (spectrum i) : ℂ)) = halfFrequencyOperator spectrum := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : j = oppositeFrequency i <;>
    simp [halfFrequencySwap, halfFrequencyOperator, h, Real.sqrt_mul (hnonneg i)]

/-- The maximum effect expectation of the weighted half-frequency swap is one
half of the sum of the nonnegative edge weights. -/
theorem half_frequency_effect_optimum (heven : (a + 1) % 2 = 0) (spectrum : Fin (a + 1) → ℝ) :
    (∃ E : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ, PositiveEffect E ∧
      (Matrix.trace (E * halfFrequencyOperator spectrum)).re =
        (1 / 2 : ℝ) * ∑ j, Real.sqrt (spectrum j * spectrum (oppositeFrequency j))) ∧
    (∀ E : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ, PositiveEffect E →
      (Matrix.trace (E * halfFrequencyOperator spectrum)).re ≤
        (1 / 2 : ℝ) * ∑ j, Real.sqrt (spectrum j * spectrum (oppositeFrequency j))) := by
  constructor
  · let E := ((2 : ℂ)⁻¹) • (1 + halfFrequencySwap a)
    refine ⟨E, swap_effect heven, ?_⟩
    rw [trace_half_operator, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (E (oppositeFrequency j) j).re = 1 / 2 := by
      have hj' := opposite_ne_self heven j
      simp [E, Matrix.add_apply, halfFrequencySwap, hj', opposite_frequency_involutive heven j]
    rw [hj, mul_comm]
  · intro E hE
    rw [trace_half_operator, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (effect_off_diagonal_le hE (opposite_ne_self heven j))
      (Real.sqrt_nonneg _)

end NPOracle.PhaseGram
