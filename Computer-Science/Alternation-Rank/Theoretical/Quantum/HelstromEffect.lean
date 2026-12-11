import Theoretical.Quantum.HelstromEffectModel

open scoped BigOperators ComplexOrder Matrix

namespace NPOracle

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem effect_conjugate {E : Matrix I I ℂ} (hE : IsBinaryEffect E)
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) :
    IsBinaryEffect (Uᴴ * E * U) := by
  refine ⟨hE.1.conjTranspose_mul_mul_same U, ?_⟩
  have h := hE.2.conjTranspose_mul_mul_same U
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU] using h

omit [Fintype I] in
private theorem effect_diagonal {E : Matrix I I ℂ} (hE : IsBinaryEffect E) (i : I) :
    0 ≤ (E i i).re ∧ (E i i).re ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (hE.2.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
  exact ⟨(Complex.nonneg_iff.mp (hE.1.diag_nonneg (i := i))).1, sub_nonneg.mp h⟩

omit [DecidableEq I] in
private theorem trace_conjugate (U E D : Matrix I I ℂ) :
    Matrix.trace (E * (U * D * Uᴴ)) = Matrix.trace ((Uᴴ * E * U) * D) := by
  calc
    _ = Matrix.trace ((E * U * D) * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Uᴴ * (E * U * D)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem real_trace_diagonal (E : Matrix I I ℂ) (d : I → ℝ) :
    (Matrix.trace (E * Matrix.diagonal (fun i => (d i : ℂ)))).re = ∑ i, (E i i).re * d i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re]

private theorem real_less_positive_part (q value : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    q * value ≤ max 0 value := by
  by_cases h : 0 ≤ value
  · rw [max_eq_right h]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 h
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos hq (le_of_not_ge h)

/-- The spectral optimum of a binary effect on a Hermitian score operator is
the sum of its positive eigenvalues. Projection to the positive eigenspace
attains the bound. -/
theorem helstrom_effect_optimum (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ E : Matrix I I ℂ, IsBinaryEffect E ∧
      (Matrix.trace (E * A)).re = ∑ i, max 0 (hA.eigenvalues i) ∧
      ∀ F : Matrix I I ℂ, IsBinaryEffect F →
        (Matrix.trace (F * A)).re ≤ ∑ i, max 0 (hA.eigenvalues i) := by
  classical
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let eigen := hA.eigenvalues
  let D := Matrix.diagonal (fun i => (eigen i : ℂ))
  have hs : A = U * D * Uᴴ := hA.spectral_theorem
  have htrace (F : Matrix I I ℂ) :
      (Matrix.trace (F * A)).re = ∑ i, ((Uᴴ * F * U) i i).re * eigen i := by
    calc
      _ = (Matrix.trace (F * (U * D * Uᴴ))).re := congrArg (fun Z => (Matrix.trace (F * Z)).re) hs
      _ = (Matrix.trace ((Uᴴ * F * U) * D)).re := congrArg Complex.re (trace_conjugate U F D)
      _ = _ := real_trace_diagonal _ _
  let step (i : I) : ℂ := if 0 < eigen i then 1 else 0
  let P := Matrix.diagonal step
  have hp : IsBinaryEffect P := by
    refine ⟨Matrix.PosSemidef.diagonal (fun i => ?_), ?_⟩
    · by_cases h : 0 < eigen i <;> simp [step, h]
    · have h : 1 - P = Matrix.diagonal (fun i => 1 - step i) := by
        unfold P
        rw [← Matrix.diagonal_sub, Matrix.diagonal_one]
      rw [h]
      apply Matrix.PosSemidef.diagonal
      intro i
      by_cases h : 0 < eigen i <;> simp [step, h]
  let E := U * P * Uᴴ
  have hE : IsBinaryEffect E := by
    have h := effect_conjugate hp Uᴴ (by rw [Matrix.conjTranspose_conjTranspose, hu'])
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hrep : Uᴴ * E * U = P := by
    calc
      _ = (Uᴴ * U) * P * (Uᴴ * U) := by simp only [E, Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.one_mul, Matrix.mul_one]
  refine ⟨E, hE, ?_, fun F hF => ?_⟩
  · rw [htrace, hrep]
    apply Finset.sum_congr rfl
    intro i _
    change (P i i).re * eigen i = max 0 (eigen i)
    by_cases h : 0 < eigen i
    · simp [P, step, h, max_eq_right h.le]
    · simp [P, step, h, max_eq_left (le_of_not_gt h)]
  · have hh := effect_conjugate hF U hu
    rw [htrace]
    exact Finset.sum_le_sum fun i _ =>
      real_less_positive_part _ _ (effect_diagonal hh i).1 (effect_diagonal hh i).2

private theorem positive_part (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_left h, abs_of_nonpos h]
    ring

/-- Helstrom discrimination for two trace-one density matrices with equal
prior probabilities. The spectral expression is the trace norm of their
Hermitian difference. -/
theorem helstrom_density_optimum (ρ₀ ρ₁ : Matrix I I ℂ) (h₀ : ρ₀.PosSemidef) (h₁ : ρ₁.PosSemidef)
    (ht₀ : (Matrix.trace ρ₀).re = 1) (ht₁ : (Matrix.trace ρ₁).re = 1) :
    let hΔ := h₀.isHermitian.sub h₁.isHermitian
    let best : ℝ := 1 / 2 + (∑ i, |hΔ.eigenvalues i|) / 4
    ∃ E : Matrix I I ℂ, IsBinaryEffect E ∧ binaryDensitySuccess ρ₀ ρ₁ E = best ∧
      ∀ F, IsBinaryEffect F → binaryDensitySuccess ρ₀ ρ₁ F ≤ best := by
  let Δ := ρ₀ - ρ₁
  let hΔ : Δ.IsHermitian := h₀.isHermitian.sub h₁.isHermitian
  have hsum : (∑ i, hΔ.eigenvalues i) = 0 := by
    have h := congrArg Complex.re hΔ.trace_eq_sum_eigenvalues
    change (Matrix.trace (ρ₀ - ρ₁)).re = _ at h
    simpa [Matrix.trace_sub, Complex.re_sum, ht₀, ht₁] using h.symm
  have hpositive : (∑ i, max 0 (hΔ.eigenvalues i)) = (∑ i, |hΔ.eigenvalues i|) / 2 := by
    simp_rw [positive_part]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, zero_add]
  have hscore (E : Matrix I I ℂ) :
      binaryDensitySuccess ρ₀ ρ₁ E = 1 / 2 + (Matrix.trace (E * Δ)).re / 2 := by
    simp [binaryDensitySuccess, Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, ht₁]
    ring
  obtain ⟨E, hE, heq, hbest⟩ := helstrom_effect_optimum Δ hΔ
  refine ⟨E, hE, ?_, fun F hF => ?_⟩
  · rw [hscore, heq, hpositive]
    ring
  · rw [hscore]
    have hh := hbest F hF
    rw [hpositive] at hh
    linarith

end NPOracle
