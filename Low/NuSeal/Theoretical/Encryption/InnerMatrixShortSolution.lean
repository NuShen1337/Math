import Theoretical.Encryption.InnerMatrixSchemeLaws
import MathlibImports

/-! # Every short integer solution of the original inner matrix

This is the independent all-short-solutions property of original §4.4.
The coordinates in the first block are arbitrary integers, not assumed Boolean
and not assumed to be the honest fixed-weight secret. The proof uses the exact
generated parameter budgets to lift the weight row, and then reserves at least
h units of squared norm for that block. It does not construct or claim any
matching outer OT receiver state.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators

/-- The integer norm used for arbitrary matrix solutions, before reduction modulo q. -/
def integerNormSq (c : Config) (v : Column c → Int) : Int := ∑ i, v i ^ 2

theorem integerNormSq_eq (c : Config) (v : Column c → Int) :
    integerNormSq c v = (∑ i, v (.inl i) ^ 2) + ∑ j, v (.inr j) ^ 2 := by
  simp only [integerNormSq, Fintype.sum_sum_type]

/-- The original logarithmic budget makes even this loose dimension bound sufficient. -/
theorem ofCompiler_m_le_square (p : Compiler.Parameters) :
    (Config.ofCompiler p).m ≤ p.n ^ 2 := by
  have hlog := (Compiler.parameter_log_budgets p).1
  have hb : 2 * p.b + 9 ≤ p.n := by omega
  have hm := Nat.mul_le_mul_left p.n hb
  simpa only [Config.m, Config.bq, Config.ofCompiler, Nat.add_assoc,
    show 5 + 4 = 9 by norm_num, pow_two] using hm

/-- A stronger integer no-wrap budget, proved from the genuine generated parameters. -/
theorem ofCompiler_sum_budget (p : Compiler.Parameters) :
    (Config.ofCompiler p).h + (Config.ofCompiler p).K0 < (Config.ofCompiler p).q := by
  have hm := ofCompiler_m_le_square p
  have hh : 2 * (Config.ofCompiler p).h ≤ (Config.ofCompiler p).m := by
    unfold Config.h
    omega
  have hB := Compiler.parameter_radius_square_lt p
  have hq := (Compiler.parameter_prime_interval p).1
  change (Config.ofCompiler p).h + ((Config.ofCompiler p).h + p.radius ^ 2) < p.q
  omega

/-- The real square-root inequality stated verbatim in original §4.4 also follows
from the generated budgets; it is not an assumption of the short-solution theorem. -/
theorem ofCompiler_sqrt_sum_budget (p : Compiler.Parameters) :
    ((Config.ofCompiler p).h : ℝ) +
      Real.sqrt (((Config.ofCompiler p).m : ℝ) * (Config.ofCompiler p).K0) <
      ((Config.ofCompiler p).q : ℝ) := by
  have hm := ofCompiler_m_le_square p
  have hh : 2 * (Config.ofCompiler p).h ≤ (Config.ofCompiler p).m := by
    unfold Config.h
    omega
  have hB := Compiler.parameter_radius_square_lt p
  have hq := (Compiler.parameter_prime_interval p).1
  have hbudget : (Config.ofCompiler p).h +
      ((Config.ofCompiler p).m + (Config.ofCompiler p).K0) < (Config.ofCompiler p).q := by
    change (Config.ofCompiler p).h + ((Config.ofCompiler p).m +
      ((Config.ofCompiler p).h + p.radius ^ 2)) < p.q
    omega
  have hbudgetR : ((Config.ofCompiler p).h : ℝ) +
      ((Config.ofCompiler p).m + (Config.ofCompiler p).K0) < (Config.ofCompiler p).q := by
    exact_mod_cast hbudget
  have hsqrt : Real.sqrt (((Config.ofCompiler p).m : ℝ) * (Config.ofCompiler p).K0) ≤
      ((Config.ofCompiler p).m : ℝ) + (Config.ofCompiler p).K0 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hprod : 0 ≤ ((Config.ofCompiler p).m : ℝ) * (Config.ofCompiler p).K0 :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith [sq_nonneg ((Config.ofCompiler p).m : ℝ),
        sq_nonneg ((Config.ofCompiler p).K0 : ℝ)]
  linarith

/-- Integrality gives the useful linear lower bound on a coordinate's energy. -/
theorem integer_le_square (x : Int) : x ≤ x ^ 2 := by
  by_cases hx : x ≤ 0
  · exact le_trans hx (sq_nonneg x)
  · have hx1 : 1 ≤ x := by omega
    nlinarith

/-- The same bound controls both signs, and hence the absolute sum without roots. -/
theorem integer_abs_le_square (x : Int) : |x| ≤ x ^ 2 := by
  rw [abs_le]
  constructor
  · have h := integer_le_square (-x)
    nlinarith
  · exact integer_le_square x

/-- No hidden Booleanity is needed to bound the sum of the first block. -/
theorem firstBlock_sum_abs_le_norm (c : Config) (v : Column c → Int) :
    |∑ i, v (.inl i)| ≤ integerNormSq c v := by
  have hs : |∑ i, v (.inl i)| ≤ ∑ i, |v (.inl i)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsq : (∑ i, |v (.inl i)|) ≤ ∑ i, v (.inl i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => integer_abs_le_square (v (.inl i)))
  have hz : 0 ≤ ∑ j, v (.inr j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rw [integerNormSq_eq]
  linarith

/-- Reading the actual all-ones row gives a congruence for the integer sum. -/
theorem matrix_solution_sum_cast (c : Config) (pk : PublicKey c) (v : Column c → Int)
    (hv : (matrix c pk).mulVec (fun i => (v i : ZMod c.q)) = target c pk) :
    ((∑ i, v (.inl i) : Int) : ZMod c.q) = (c.h : ZMod c.q) := by
  have h := congrFun hv (Sum.inl (Sum.inr ()))
  simpa [Matrix.mulVec, dotProduct, matrix, target, Fintype.sum_sum_type,
    Int.cast_sum] using h

/-- Reading the actual lower block preserves exactly the public G and target. -/
theorem matrix_solution_G (c : Config) (pk : PublicKey c) (v : Column c → Int)
    (hv : (matrix c pk).mulVec (fun i => (v i : ZMod c.q)) = target c pk) :
    pk.2.1.mulVec (fun j => (v (.inr j) : ZMod c.q)) = pk.2.2 := by
  funext i
  have h := congrFun hv (Sum.inr i)
  simpa [Matrix.mulVec, dotProduct, matrix, target, Fintype.sum_sum_type] using h

/-- The generated budget bounds the actual integer discrepancy strictly below q. -/
theorem short_solution_sum_discrepancy_lt (p : Compiler.Parameters)
    (v : Column (Config.ofCompiler p) → Int)
    (hnorm : integerNormSq (Config.ofCompiler p) v ≤ ((Config.ofCompiler p).K0 : Int)) :
    |(∑ i, v (.inl i)) - ((Config.ofCompiler p).h : Int)| <
      ((Config.ofCompiler p).q : Int) := by
  have hs := firstBlock_sum_abs_le_norm (Config.ofCompiler p) v
  have hp : ((Config.ofCompiler p).h : Int) + (Config.ofCompiler p).K0 <
      (Config.ofCompiler p).q := by exact_mod_cast ofCompiler_sum_budget p
  have ht := abs_sub ((∑ i, v (.inl i)) : Int) ((Config.ofCompiler p).h : Int)
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at ht
  linarith

/-- The modular weight row lifts for every short integer solution. -/
theorem short_solution_sum_eq (p : Compiler.Parameters)
    (pk : PublicKey (Config.ofCompiler p)) (v : Column (Config.ofCompiler p) → Int)
    (hv : (matrix (Config.ofCompiler p) pk).mulVec
      (fun i => (v i : ZMod (Config.ofCompiler p).q)) = target (Config.ofCompiler p) pk)
    (hnorm : integerNormSq (Config.ofCompiler p) v ≤ ((Config.ofCompiler p).K0 : Int)) :
    (∑ i, v (.inl i)) = ((Config.ofCompiler p).h : Int) := by
  have hmod := matrix_solution_sum_cast (Config.ofCompiler p) pk v hv
  have hcast : (((∑ i, v (.inl i)) - ((Config.ofCompiler p).h : Int) : Int) :
      ZMod (Config.ofCompiler p).q) = 0 := by
    simp only [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have habs := short_solution_sum_discrepancy_lt p v hnorm
  have he : (∑ i, v (.inl i)) - ((Config.ofCompiler p).h : Int) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast]
    have h := habs
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  omega

/-- Original §4.4: every short solution yields a genuine short compiler answer.
No equality with the planted answer or with the outer OT state is asserted. -/
theorem every_short_solution (p : Compiler.Parameters)
    (pk : PublicKey (Config.ofCompiler p)) (v : Column (Config.ofCompiler p) → Int)
    (hv : (matrix (Config.ofCompiler p) pk).mulVec
      (fun i => (v i : ZMod (Config.ofCompiler p).q)) = target (Config.ofCompiler p) pk)
    (hnorm : integerNormSq (Config.ofCompiler p) v ≤ ((Config.ofCompiler p).K0 : Int)) :
    (∑ i, v (.inl i)) = ((Config.ofCompiler p).h : Int) ∧
    ((Config.ofCompiler p).h : Int) ≤ ∑ i, v (.inl i) ^ 2 ∧
    (∑ j, v (.inr j) ^ 2) ≤ ((Config.ofCompiler p).radius : Int) ^ 2 ∧
    pk.2.1.mulVec (fun j => (v (.inr j) : ZMod (Config.ofCompiler p).q)) = pk.2.2 := by
  have hsum := short_solution_sum_eq p pk v hv hnorm
  have hs : ((Config.ofCompiler p).h : Int) ≤ ∑ i, v (.inl i) ^ 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum (fun i _ => integer_le_square _)
  refine ⟨hsum, hs, ?_, matrix_solution_G _ pk v hv⟩
  rw [integerNormSq_eq] at hnorm
  simp only [Config.K0, Nat.cast_add, Nat.cast_pow] at hnorm
  linarith

end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.ofCompiler_sum_budget
#print axioms NuSeal.InnerMatrixScheme.ofCompiler_sqrt_sum_budget
#print axioms NuSeal.InnerMatrixScheme.every_short_solution
