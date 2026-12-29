import Theoretical.Foundations.FiniteTest.LengthMatrix

/-! # Polynomial size of entrywise tests -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s i : ℕ} {A B : ArrayExpr} {z : ℚ}

theorem square_weight {a : Term} (ha : a.weight w ≤ allowance s i) :
    a.sq.weight w ≤ allowance s (i+1) := by
  have := allowance_min s i
  have := allowance_large s i
  rw [Term.sq,Term.weight]
  omega

theorem target_weight (hz : w z ≤ s) (h₀ : w 0 ≤ s) :
    MatrixBound w s 1 d (target z) := by
  intro a _ b _
  unfold target
  split
  · exact ⟨square_weight (const_weight hz),const_weight h₀⟩
  · exact ⟨const_weight h₀,const_weight h₀⟩

theorem MatrixBound.equalities (ha : MatrixBound w s i d A) (hb : MatrixBound w s i d B)
    (h : w (-1) ≤ s) (h₀ : w 0 ≤ s) (hd : d ≤ s) :
    (entries d A B).weight w ≤ allowance s (i+3) :=
  term_total_weight h₀ hd fun _ h₁ => term_total_weight h₀ hd fun _ h₂ =>
    (ha _ h₁ _ h₂).gap (hb _ h₁ _ h₂) h

theorem MatrixBound.imaginary (ha : MatrixBound w s i d A) (h₀ : w 0 ≤ s) (hd : d ≤ s) :
    (imag d A).weight w ≤ allowance s (i+3) :=
  term_total_weight h₀ hd fun _ h₁ => term_total_weight h₀ hd fun _ h₂ =>
    square_weight (ha _ h₁ _ h₂).2

theorem MatrixBound.norm (ha : MatrixBound w s i d A) (hb : MatrixBound w s i d B)
    (h : w (-1) ≤ s) (h₀ : w 0 ≤ s) (hd : d ≤ s) (hz : w z ≤ s) :
    (normTest d z A B).weight w ≤ allowance s (i+7) :=
  ((ha.gram h h₀ hd).add (hb.gram h h₀ hd)).equalities
    ((target_weight hz h₀).loosen (by omega)) h h₀ hd

end BoundaryDomains.FiniteTest
