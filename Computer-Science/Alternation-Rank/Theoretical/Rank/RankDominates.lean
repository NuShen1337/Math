import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace NPOracle.NondeterministicTime.Diagonal

open Filter Polynomial

private theorem decay (p : Polynomial Nat) :
    Tendsto (fun n : Nat => ((p.eval n : Nat) : ℝ) / 2^n) atTop (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,Nat.cast_add,add_div,zero_add] using hp.add hq
  | monomial d c =>
    have h := (tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)).const_mul (c : ℝ)
    simpa only [eval_monomial,Nat.cast_mul,Nat.cast_pow,mul_div_assoc,mul_zero] using h

theorem dominates (p : Polynomial Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → p.eval n ≤ 2^n := by
  have h := (decay p).eventually_lt_const (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,fun n hn => ?_⟩
  have e := (div_lt_iff₀ (show (0 : ℝ) < 2^n by positivity)).mp (hN n hn)
  rw [one_mul] at e
  exact_mod_cast e.le

end NPOracle.NondeterministicTime.Diagonal
