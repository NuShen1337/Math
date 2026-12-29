import Theoretical.Foundations.FiniteTest.LengthBase

/-! # Polynomial size of a bounded sum or product -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s i : ℕ} {f : ℕ → Term}

theorem sum_weight (h : w 0 ≤ s) (hf : ∀ j < n, (f j).weight w ≤ allowance s i) :
    (Term.total n f).weight w ≤ (s+1) + n * (allowance s i + 1) := by
  induction n with
  | zero => simp [Term.total,Term.weight,h]
  | succ n ih =>
    rw [Term.total,Term.weight,Nat.succ_mul]
    have := ih fun j hj => hf j (by omega)
    have := hf n (by omega)
    omega

theorem prod_weight (h : w 1 ≤ s) (hf : ∀ j < n, (f j).weight w ≤ allowance s i) :
    (Term.any n f).weight w ≤ (s+1) + n * (allowance s i + 1) := by
  induction n with
  | zero => simp [Term.any,Term.weight,h]
  | succ n ih =>
    rw [Term.any,Term.weight,Nat.succ_mul]
    have := ih fun j hj => hf j (by omega)
    have := hf n (by omega)
    omega

theorem bounded_total (hn : n ≤ s) :
    (s+1) + n * (allowance s i + 1) ≤ allowance s (i+1) := by
  rw [allowance_next]
  have ha := allowance_min s i
  nlinarith [Nat.mul_le_mul_right (allowance s i) hn,Nat.zero_le (s * allowance s i)]

theorem term_total_weight (h : w 0 ≤ s) (hn : n ≤ s)
    (hf : ∀ j < n, (f j).weight w ≤ allowance s i) :
    (Term.total n f).weight w ≤ allowance s (i+1) :=
  (sum_weight h hf).trans (bounded_total hn)

end BoundaryDomains.FiniteTest
