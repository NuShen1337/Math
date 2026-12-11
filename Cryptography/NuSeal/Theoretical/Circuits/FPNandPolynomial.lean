import Complexitylib.Classes.PCP

/-!
# All-length polynomial budgets for bundled NAND circuits

The coefficient sum gives a concrete power bound valid at every input length,
including zero. The circuit budget below is a fixed polynomial obtained using
polynomial arithmetic and composition.
-/
namespace NuSeal.FPNandPolynomial

/-- A constructive constant for an all-length natural-polynomial bound. -/
def coefficientSum (p : Polynomial Nat) : Nat :=
  ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i

/-- Natural-coefficient polynomial evaluation is monotone. -/
theorem eval_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Unlike an eventual asymptotic bound, this estimate also covers length zero. -/
theorem eval_le_coefficientSum_mul_succ_pow (p : Polynomial Nat) (n : Nat) :
    p.eval n ≤ coefficientSum p * (n + 1) ^ p.natDegree := by
  calc
    p.eval n ≤ p.eval (n + 1) := eval_mono p (Nat.le_succ n)
    _ ≤ coefficientSum p * (n + 1) ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range, coefficientSum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : i ≤ p.natDegree := by
        rw [Finset.mem_range] at hi
        omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hi')

/-- The explicit witnesses are the coefficient sum and the natural degree. -/
theorem exists_all_length_power_bound (p : Polynomial Nat) :
    ∃ A d : Nat, ∀ n, p.eval n ≤ A * (n + 1) ^ d :=
  ⟨coefficientSum p, p.natDegree, eval_le_coefficientSum_mul_succ_pow p⟩

/-- Polynomial input length supplied to the bit-deciding machine. -/
noncomputable def bitInputLength (m : Polynomial Nat) : Polynomial Nat :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + m

@[simp] theorem eval_bitInputLength (m : Polynomial Nat) (n : Nat) :
    (bitInputLength m).eval n = 2 * n + 2 + m.eval n := by
  simp [bitInputLength]

/-- The exact gate budget from bundling `m.eval n` single-output circuits. -/
noncomputable def bundleBudget (C : Nat) (p m : Polynomial Nat) : Polynomial Nat :=
  m * (Polynomial.C 3 + Polynomial.C (4 * C) *
    (p.comp (bitInputLength m) + Polynomial.C 2) ^ 3)

@[simp] theorem eval_bundleBudget (C : Nat) (p m : Polynomial Nat) (n : Nat) :
    (bundleBudget C p m).eval n =
      m.eval n * (3 + 4 * C * (p.eval (2 * n + 2 + m.eval n) + 2) ^ 3) := by
  simp [bundleBudget, Polynomial.eval_comp]

/-- An explicit all-length power bound for the bundled-circuit gate budget. -/
theorem bundleBudget_all_length_bound (C : Nat) (p m : Polynomial Nat) (n : Nat) :
    m.eval n * (3 + 4 * C * (p.eval (2 * n + 2 + m.eval n) + 2) ^ 3) ≤
      coefficientSum (bundleBudget C p m) * (n + 1) ^ (bundleBudget C p m).natDegree := by
  rw [← eval_bundleBudget]
  exact eval_le_coefficientSum_mul_succ_pow (bundleBudget C p m) n

/-- Package the fixed polynomial witnessing the exact budget. -/
theorem exists_bundleBudget (C : Nat) (p m : Polynomial Nat) :
    ∃ q : Polynomial Nat, ∀ n,
      q.eval n = m.eval n *
        (3 + 4 * C * (p.eval (2 * n + 2 + m.eval n) + 2) ^ 3) :=
  ⟨bundleBudget C p m, eval_bundleBudget C p m⟩

/-- Existential power-form packaging for family-resource theorems. -/
theorem exists_bundleBudget_all_length_bound (C : Nat) (p m : Polynomial Nat) :
    ∃ A d : Nat, ∀ n,
      m.eval n * (3 + 4 * C * (p.eval (2 * n + 2 + m.eval n) + 2) ^ 3) ≤
        A * (n + 1) ^ d :=
  ⟨coefficientSum (bundleBudget C p m), (bundleBudget C p m).natDegree,
    bundleBudget_all_length_bound C p m⟩

end NuSeal.FPNandPolynomial
