import Theoretical.Foundations.FiniteTest.LengthEntries

/-! # Unary labels for table entries, edge factors and scalar slack -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s D a b : ℕ} {z t : ℚ}

theorem coords_weight (h : 10 + 2*n + 2*d ≤ s) (hk : k ≤ 2)
    (ha : a ≤ n) (hb : b ≤ n) : MatrixBound w s 0 d (coords k a b) := by
  intro r hr c hc
  simp only [PartBound,coords,Term.weight,allowance_zero]
  omega

theorem input_weight (h : 10 + 2*n + 2*d ≤ s) (ha : a < n) :
    MatrixBound w s 0 d (input a) :=
  coords_weight h (by decide) ha.le (Nat.zero_le _)

theorem formula_sizes (h : lengthBase w n D z t ≤ s) (hd : d ≤ D) :
    10 + 2*n + 2*d ≤ s ∧ d ≤ s ∧ n ≤ s ∧ w 0 ≤ s ∧ w 1 ≤ s ∧ w (-1) ≤ s ∧
      w z ≤ s ∧ w t ≤ s := by
  unfold lengthBase at h
  omega

end BoundaryDomains.FiniteTest
