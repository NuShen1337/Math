import Theoretical.Foundations.FiniteTest.LengthPair

/-! # Length of an expanded matrix product -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s i j : ℕ} {A B : ArrayExpr}

theorem MatrixBound.loosen (ha : MatrixBound w s i d A) (h : i ≤ j) : MatrixBound w s j d A :=
  fun _ h₁ _ h₂ => (ha _ h₁ _ h₂).loosen h

theorem MatrixBound.add (ha : MatrixBound w s i d A) (hb : MatrixBound w s i d B) :
    MatrixBound w s (i+1) d (plus A B) :=
  fun _ h₁ _ h₂ => (ha _ h₁ _ h₂).sum (hb _ h₁ _ h₂)

theorem MatrixBound.adjoint (ha : MatrixBound w s i d A) (h : w (-1) ≤ s) :
    MatrixBound w s (i+1) d (adj A) :=
  fun _ h₁ _ h₂ => (ha _ h₂ _ h₁).adj h

theorem MatrixBound.mul (ha : MatrixBound w s i d A) (hb : MatrixBound w s i d B)
    (h : w (-1) ≤ s) (h₀ : w 0 ≤ s) (hd : d ≤ s) :
    MatrixBound w s (i+2) d (times d A B) :=
  fun _ h₁ _ h₂ => parts_total h₀ hd fun _ ha' =>
    (ha _ h₁ _ ha').mul (hb _ ha' _ h₂) h

theorem MatrixBound.gram (ha : MatrixBound w s i d A) (h : w (-1) ≤ s) (h₀ : w 0 ≤ s)
    (hd : d ≤ s) : MatrixBound w s (i+3) d (times d (adj A) A) :=
  (ha.adjoint h).mul (ha.loosen (Nat.le_succ _)) h h₀ hd

end BoundaryDomains.FiniteTest
