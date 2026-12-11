import Theoretical.Quantum.Measurement
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle

variable {B : Type} [Fintype B]

private theorem mask_norm_event (event : B → Prop) (x : EuclideanSpace ℂ B) :
    ‖basisMask event x‖ = Real.sqrt (eventProbability event x) := by
  classical
  rw [basisMask_norm, eventProbability]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : event b <;> simp [hb]

private theorem split_inner (event : B → Prop) (x y : EuclideanSpace ℂ B) :
    inner ℂ x y = inner ℂ (basisMask event x) (basisMask event y) +
      inner ℂ (basisMask (fun b => ¬ event b) x) (basisMask (fun b => ¬ event b) y) := by
  classical
  simp only [PiLp.inner_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change inner ℂ (x b) (y b) = inner ℂ (basisMask event x b) (basisMask event y b) +
    inner ℂ (basisMask (fun b => ¬ event b) x b) (basisMask (fun b => ¬ event b) y b)
  by_cases hb : event b <;> simp [hb]

private theorem binary_overlap_bound (ε p q : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hp : p ≤ 1) (hq : 0 ≤ q) (hyes : 1 - ε ≤ p) (hno : q ≤ ε) :
    Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) ≤
      2 * Real.sqrt (ε * (1 - ε)) := by
  let A := Real.sqrt p
  let B := Real.sqrt (1 - p)
  let C := Real.sqrt q
  let D := Real.sqrt (1 - q)
  have hε₁ : 0 ≤ 1 - ε := by linarith only [hhalf]
  have hA : A ^ 2 = p := Real.sq_sqrt (hε₁.trans hyes)
  have hB : B ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp)
  have hC : C ^ 2 = q := Real.sq_sqrt hq
  have hD : D ^ 2 = 1 - q := Real.sq_sqrt (sub_nonneg.mpr (by linarith only [hno, hhalf]))
  have hAD : 1 - ε ≤ A * D := by
    have hu : Real.sqrt (1 - ε) ≤ A := Real.sqrt_le_sqrt hyes
    have hv : Real.sqrt (1 - ε) ≤ D := Real.sqrt_le_sqrt (by linarith only [hno])
    have h := mul_le_mul hu hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [← pow_two, Real.sq_sqrt hε₁] at h
  have hBC : B * C ≤ ε := by
    have hu : B ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by linarith only [hyes])
    have hv : C ≤ Real.sqrt ε := Real.sqrt_le_sqrt hno
    have h := mul_le_mul hu hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [← pow_two, Real.sq_sqrt hε] at h
  have he : (A * C + B * D) ^ 2 + (A * D - B * C) ^ 2 = 1 := by
    rw [show (A * C + B * D) ^ 2 + (A * D - B * C) ^ 2 =
      (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) by ring, hA, hB, hC, hD]
    ring
  have hl : 1 - 2 * ε ≤ A * D - B * C := by linarith only [hAD, hBC]
  have hs : (1 - 2 * ε) ^ 2 ≤ (A * D - B * C) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hhalf]) hl _
  change A * C + B * D ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hε hε₁)]
  nlinarith only [he, hs]

/-- A binary measurement with worst-case error ε has overlap at most
2 sqrt(ε(1-ε)) between normalized states carrying opposite labels. -/
theorem measurement_inner_bound (event : B → Prop) (x y : EuclideanSpace ℂ B)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hyes : 1 - ε ≤ eventProbability event x) (hno : eventProbability event y ≤ ε) :
    ‖inner ℂ x y‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  let p := eventProbability event x
  let q := eventProbability event y
  have hx₀ : eventProbability (fun b => ¬ event b) x = 1 - p :=
    eq_sub_of_add_eq' (eventProbability_compl_add event x hx)
  have hy₀ : eventProbability (fun b => ¬ event b) y = 1 - q :=
    eq_sub_of_add_eq' (eventProbability_compl_add event y hy)
  calc
    _ ≤ ‖inner ℂ (basisMask event x) (basisMask event y)‖ +
        ‖inner ℂ (basisMask (fun b => ¬ event b) x) (basisMask (fun b => ¬ event b) y)‖ := by
      conv_lhs => rw [split_inner event x y]
      exact norm_add_le _ _
    _ ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) := by
      simpa only [mask_norm_event, hx₀, hy₀, p, q] using
        add_le_add (norm_inner_le_norm (𝕜 := ℂ) (basisMask event x) (basisMask event y))
          (norm_inner_le_norm (𝕜 := ℂ) (basisMask (fun b => ¬ event b) x) (basisMask (fun b => ¬ event b) y))
    _ ≤ _ := binary_overlap_bound ε p q hε hhalf (eventProbability_le_one _ _ hx)
      (eventProbability_nonneg _ _) hyes hno

end NPOracle
