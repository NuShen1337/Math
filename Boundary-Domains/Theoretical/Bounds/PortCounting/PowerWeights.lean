import Statement.Bounds.PortCounting.WeightBits
import Theoretical.Foundations.FiniteDecision.FractionCode
import Theoretical.Foundations.FiniteDecision.TermBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Linear binary descriptions of positive semidefinite weights -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Polynomial FiniteTest

theorem weight_injective : Function.Injective weightWord := by
  intro A B he
  simp only [weightWord,binary_prefix] at he
  ext i j
  fin_cases i <;> fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2.1

theorem constant_word (n : ℕ) : (weightWord (constantWeight n)).length = 8*n+12 := by
  simp only [weightWord,constantWeight,of_apply,List.length_append,List.length_nil,
    binary_size,Nat.size_pow]
  omega

theorem constant_data (n : ℕ) :
    let A := constantWeight n
    let B := A.map (Nat.cast : ℕ → ℝ)
    B.PosSemidef ∧ (∀ i, ∑ j, B i j = 2*2^n) ∧
      ∀ i j, (multiplicities A i j:ℝ) = B i j - (if i = j then B i i else 0) := by
  have h := (posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1:ℝ))).smul
    (show (0:ℝ) ≤ 2^n by positivity)
  refine ⟨?_,fun i => ?_,fun i j => ?_⟩
  · convert h using 1
    ext i j
    simp [constantWeight,vecMulVec]
  · simp [constantWeight,two_mul]
  · split_ifs with e <;> simp [multiplicities,e,constantWeight]

theorem polynomial_small (p : ℕ[X]) :
    ∀ᶠ n : ℕ in atTop, p.eval n < 2^n := by
  have hl (i : ℕ) :
      Tendsto (fun n : ℕ => ((p.coeff i:ℝ) * n^i)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using
      (tendsto_pow_const_div_const_pow_of_one_lt i (r := 2) (by norm_num)).const_mul
        (p.coeff i:ℝ)
  have he : Tendsto (fun n : ℕ => ((p.eval n:ℕ):ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [eval_eq_sum_range,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Finset.sum_div,
      Finset.sum_const_zero] using tendsto_finsetSum (range (p.natDegree+1)) (fun i _ => hl i)
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  have h : ((p.eval n:ℕ):ℝ) < (2:ℝ)^n := (div_lt_one (by positivity)).mp hn
  exact_mod_cast h

end BoundaryDomains.Bounds.Weighted
