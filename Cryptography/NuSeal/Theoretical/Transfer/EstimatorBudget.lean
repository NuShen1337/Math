import Theoretical.Probability.FiniteProbability
import Theoretical.Transfer.Parameters
import MathlibImports

namespace NuSeal
open scoped BigOperators

/-- The smallest dyadic exponent covering `2*m`, for a positive probe count. -/
def probeBudgetBits (m : Nat) : Nat := bitLength (2 * m - 1)

theorem probeBudgetBits_covers (m : Nat) (hm : 0 < m) :
    2 * m ≤ 2 ^ probeBudgetBits m := by
  have h := (bitLength_le_iff (2 * m - 1) (bitLength (2 * m - 1)) (by omega)).mp
    (Nat.le_refl _)
  unfold probeBudgetBits
  omega

theorem probeBudgetBits_minimum (m b : Nat) (hm : 0 < m) :
    probeBudgetBits m ≤ b ↔ 2 * m ≤ 2 ^ b := by
  unfold probeBudgetBits
  rw [bitLength_le_iff _ _ (by omega)]
  omega

/-- Exact rational-threshold sample budget. The rational input is the known
advantage threshold, not the (possibly irrational) Bernoulli success mean. -/
def extractorSampleCount (zeta : ℚ) (kappa bits : Nat) : Nat :=
  ⌈(32 / zeta ^ 2) * (kappa + bits : ℚ)⌉₊

theorem extractorSampleCount_pos (zeta : ℚ) (kappa bits : Nat)
    (hz : 0 < zeta) (hk : 0 < kappa + bits) :
    0 < extractorSampleCount zeta kappa bits := by
  change 1 ≤ ⌈(32 / zeta ^ 2) * (kappa + bits : ℚ)⌉₊
  apply Nat.one_le_ceil_iff.mpr
  have hk' : (0 : ℚ) < kappa + bits := by exact_mod_cast hk
  positivity

theorem extractorSampleCount_budget (zeta : ℚ) (kappa bits : Nat)
    (hz : 0 < zeta) :
    (32 : ℝ) * (kappa + bits) ≤
      (extractorSampleCount zeta kappa bits : ℝ) * (zeta : ℝ) ^ 2 := by
  have hc := Nat.le_ceil ((32 / zeta ^ 2) * (kappa + bits : ℚ))
  have hz2 : 0 < zeta ^ 2 := sq_pos_of_pos hz
  have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hz2)
  have heq : ((32 / zeta ^ 2) * (kappa + bits : ℚ)) * zeta ^ 2 =
      (32 : ℚ) * (kappa + bits) := by
    field_simp
  rw [heq] at hmul
  unfold extractorSampleCount
  exact_mod_cast hmul

theorem exp_neg_nat_le_half_pow (n : Nat) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  have htwo : (2 : ℝ) < Real.exp 1 := by
    norm_num [Finset.sum_range_succ] at hsum
    linarith
  have he : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    exact le_of_lt (by simpa only [one_div] using
      one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) htwo)
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) he n
  simpa only [← Real.exp_nat_mul, mul_neg_one] using hp

/-- The exact dyadic arithmetic after a union bound. There is no assumption
that failures of different probes are independent. -/
theorem probe_union_exponential_budget (m kappa bits : Nat) (energy failure : ℝ)
    (hbits : 2 * m ≤ 2 ^ bits) (henergy : (kappa + bits : ℝ) ≤ energy)
    (hfailure : failure ≤ (2 * m : ℝ) * Real.exp (-energy)) :
    failure ≤ (1 / 2 : ℝ) ^ kappa := by
  have hexp : Real.exp (-energy) ≤ Real.exp (-(kappa + bits : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hnat := exp_neg_nat_le_half_pow (kappa + bits)
  have htail : Real.exp (-energy) ≤ (1 / 2 : ℝ) ^ (kappa + bits) := by
    exact le_trans hexp (by simpa using hnat)
  have hbits' : (2 * m : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast hbits
  have hscale : (2 * m : ℝ) * (1 / 2 : ℝ) ^ bits ≤ 1 := by
    rw [one_div, inv_pow]
    exact (mul_inv_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) bits)).mpr
      (by simpa using hbits')
  have hprod := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * m)
  have hpow := mul_le_mul_of_nonneg_right hscale
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ kappa)
  rw [pow_add] at hprod
  nlinarith

/-- All per-probe Hoeffding bounds imply the specified simultaneous-error
budget with a computable rational sample count and integer dyadic ceiling. -/
theorem simultaneous_estimation_budget {Ω : Type*} [Fintype Ω]
    (μ : FiniteRealLaw Ω) (m kappa : Nat) (hm : 0 < m) (zeta : ℚ)
    (hz : 0 < zeta) (bad : Fin m → Ω → Prop)
    (htail : ∀ j, μ.prob (bad j) ≤ 2 * Real.exp
      (-2 * (extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) *
        ((zeta : ℝ) / 8) ^ 2)) :
    μ.prob (fun ω => ∃ j, bad j ω) ≤ (1 / 2 : ℝ) ^ kappa := by
  have hu := μ.prob_exists_le_sum bad
  have hsum : (∑ j, μ.prob (bad j)) ≤ (2 * m : ℝ) * Real.exp
      (-2 * (extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) *
        ((zeta : ℝ) / 8) ^ 2) := by
    calc
      _ ≤ ∑ _j : Fin m, 2 * Real.exp
          (-2 * (extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) *
            ((zeta : ℝ) / 8) ^ 2) := Finset.sum_le_sum fun j _ => htail j
      _ = _ := by simp; ring
  have hbudget := extractorSampleCount_budget zeta kappa (probeBudgetBits m) hz
  apply probe_union_exponential_budget m kappa (probeBudgetBits m)
    ((extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) * (zeta : ℝ) ^ 2 / 32)
    _ (probeBudgetBits_covers m hm)
  · linarith
  · have heq : -2 * (extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) *
        ((zeta : ℝ) / 8) ^ 2 =
        -((extractorSampleCount zeta kappa (probeBudgetBits m) : ℝ) *
          (zeta : ℝ) ^ 2 / 32) := by ring
    rw [heq] at hsum
    exact le_trans hu hsum

end NuSeal
