import Statement.Foundations.FiniteTest.SyntaxLength

/-! # Basic bounds for linear combinations and squared differences -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s i j : ℕ} {a b : Term}

theorem size_weight (w : ℚ → ℕ) (e : Term) : e.size ≤ e.weight w := by
  induction e with
  | coord i =>
    obtain ⟨k,a,b,i,j,c⟩ := i
    simp only [Term.size,Term.weight]
    omega
  | const _ => simp [Term.size,Term.weight]
  | plus _ _ _ _ | times _ _ _ _ =>
    simp only [Term.size,Term.weight]
    omega

theorem allowance_zero (s : ℕ) : allowance s 0 = s+1 := by simp [allowance]

theorem allowance_mono (h : i ≤ j) : allowance s i ≤ allowance s j := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) h)

theorem allowance_min (s i : ℕ) : s+1 ≤ allowance s i := by
  rw [← allowance_zero s]
  exact allowance_mono (Nat.zero_le _)

theorem allowance_next (s i : ℕ) :
    allowance s (i+1) = allowance s i * (64*(s+1)) := by
  rw [allowance,allowance,pow_succ,mul_assoc]

theorem allowance_large (s i : ℕ) : 64 * allowance s i ≤ allowance s (i+1) := by
  rw [allowance_next]
  nlinarith [Nat.zero_le (allowance s i * s)]

theorem const_weight {q : ℚ} (h : w q ≤ s) :
    (Term.const q).weight w ≤ allowance s i :=
  (Nat.succ_le_succ h).trans (allowance_min _ _)

theorem plus_weight (ha : a.weight w ≤ allowance s i) (hb : b.weight w ≤ allowance s i) :
    (a.plus b).weight w ≤ allowance s (i+1) := by
  rw [Term.weight]
  have := allowance_min s i
  have := allowance_large s i
  omega

theorem gap_weight (h : w (-1) ≤ s) (ha : a.weight w ≤ allowance s i)
    (hb : b.weight w ≤ allowance s i) :
    (a.gap b).weight w ≤ 8 * allowance s i + 8 := by
  simp only [Term.gap,Term.sq,Term.neg,Term.weight]
  have := allowance_min s i
  omega

end BoundaryDomains.FiniteTest
