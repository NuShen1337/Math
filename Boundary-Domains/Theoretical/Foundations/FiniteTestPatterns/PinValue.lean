import Theoretical.Foundations.FiniteTestPatterns.PinnedLaws

/-! # The sign coefficient is an exact zero or one in every complex algebra -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W) (c : J → Option I)

open RankRing
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

omit [StarRing R] in
theorem pin_value (b : Bool) :
    algebraMap ℂ R ((1/2:ℚ):ℂ) * (algebraMap ℂ R ((1:ℚ):ℂ) +
      algebraMap ℂ R (pin b : ℂ)) = if b then 1 else 0 := by
  rw [← map_add,← map_mul]
  cases b <;> norm_num [pin]

theorem activated (X : V ⊕ Bool → R)
    (hs : ∀ b, X (.inr b) = algebraMap ℂ R (pin b : ℂ)) (j : J) (i : I) :
    ringValue (algebraMap ℂ R) X (family (q.switched c) (gated L) (j,.inr i)) =
      if c j = some i then
        ringValue (algebraMap ℂ R) ((X ∘ Sum.inl) ∘ q.wire j) (L i) else 0 := by
  rw [ring_family,gated,ringValue,ringValue,ringValue,ringValue,ringValue,ringValue,ring_pull]
  change algebraMap ℂ R ((1/2:ℚ):ℂ) * (algebraMap ℂ R ((1:ℚ):ℂ) +
    X (.inr (decide (c j = some i)))) *
      ringValue (algebraMap ℂ R) ((X ∘ Sum.inl) ∘ q.wire j) (L i) = _
  rw [hs,pin_value]
  by_cases he : c j = some i <;> simp [he]

end BoundaryDomains.Template
