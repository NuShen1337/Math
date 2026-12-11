import Theoretical.Probability.ModuloSampler
import Theoretical.Probability.ModuloSamplerUnrank

/-! # Sharp finite modulo distance and the original sampler widths -/
namespace NuSeal.ModuloSampler
open scoped BigOperators
open FiniteRealLaw InnerMatrixScheme

theorem sum_fin_threshold (q r : Nat) (hr : r ≤ q) (u v : ℝ) :
    (∑ a : Fin q, if a.val < r then u else v) = r * u + ((q : ℝ) - r) * v := by
  induction q generalizing r with
  | zero =>
    have he : r = 0 := by omega
    subst r
    simp
  | succ q ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ,
        Nat.add_lt_add_iff_right]
      rw [ih r (by omega)]
      push_cast
      ring

theorem moduloLaw_weight_abs (T q : Nat) [NeZero T] [NeZero q] (a : Fin q) :
    |(moduloLaw T q).weight a - (uniform (Fin q)).weight a| =
      if a.val < T % q then ((q : ℝ) - (T % q : Nat)) / (q * T)
      else (T % q : Nat) / (q * (T : ℝ)) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : ((T % q : Nat) : ℝ) < q := by
    exact_mod_cast Nat.mod_lt T (Nat.pos_of_ne_zero (NeZero.ne q))
  have he : (T : ℝ) = (T % q : Nat) + q * (T / q : Nat) := by
    exact_mod_cast (Nat.mod_add_div T q).symm
  rw [moduloLaw_weight]
  simp only [uniform, Fintype.card_fin, fiberCount]
  split_ifs with ha
  · push_cast
    have heq : ((T / q : Nat) + (1 : ℝ)) / T - (q : ℝ)⁻¹ =
        ((q : ℝ) - (T % q : Nat)) / (q * T) := by
      field_simp [ne_of_gt hT, ne_of_gt hq]
      rw [he]
      ring
    rw [heq, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt (mul_pos hq hT))) ]
  · simp only [Nat.add_zero]
    have heq : ((T / q : Nat) : ℝ) / T - (q : ℝ)⁻¹ =
        -((T % q : Nat) / (q * (T : ℝ))) := by
      field_simp [ne_of_gt hT, ne_of_gt hq]
      rw [he]
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hq hT)))]

/-- Exact half-L1 distance for the complete uniform interval, including T<q. -/
theorem moduloLaw_totalVariation (T q : Nat) [NeZero T] [NeZero q] :
    totalVariation (moduloLaw T q) (uniform (Fin q)) =
      (T % q : Nat) * ((q : ℝ) - (T % q : Nat)) / (q * T) := by
  unfold totalVariation
  simp_rw [moduloLaw_weight_abs]
  rw [sum_fin_threshold q (T % q) (Nat.le_of_lt (Nat.mod_lt T
    (Nat.pos_of_ne_zero (NeZero.ne q))))]
  ring

/-- The exact numerator r(q-r) is at most q²/4. -/
theorem moduloLaw_totalVariation_le (T q : Nat) [NeZero T] [NeZero q] :
    totalVariation (moduloLaw T q) (uniform (Fin q)) ≤ (q : ℝ) / (4 * T) := by
  rw [moduloLaw_totalVariation]
  have hT : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply (div_le_div_iff₀ (mul_pos hq hT) (mul_pos (by norm_num) hT)).2
  have hs := sq_nonneg ((q : ℝ) - 2 * (T % q : Nat))
  nlinarith [mul_nonneg hT.le hs]

/-- Any deterministic processing of modulo samples has at most the same bias. -/
theorem moduloLaw_map_totalVariation_le {A : Type*} [Fintype A]
    (T q : Nat) [NeZero T] [NeZero q] (f : Fin q → A) :
    totalVariation ((moduloLaw T q).map f) ((uniform (Fin q)).map f) ≤
      (q : ℝ) / (4 * T) :=
  (totalVariation_map_le _ _ f).trans (moduloLaw_totalVariation_le T q)

end NuSeal.ModuloSampler
