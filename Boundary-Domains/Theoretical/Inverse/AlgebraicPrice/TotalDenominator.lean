import Theoretical.Inverse.AlgebraicPrice.PartialFraction

/-! # Rational translation and sign change with the same denominator -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem translated_prefix (W : Weights) (B : ℕ → Prop) (q : ℚ) (i : ℕ) :
    ∃ a : ℤ, (q:ℝ)-(W.prefixSum B (i+1):ℝ)=(a:ℝ)/(W.combined q i:ℝ) := by
  obtain ⟨b,hb⟩ := scaled_prefix W B (i+1)
  have hd : (W.combined q i:ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (W.combined_gt q i)).ne'
  have hq : (q:ℝ)*q.den=q.num := by
    rw [Rat.cast_def q,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  refine ⟨q.num*W.common (i+1)-b*q.den,?_⟩
  rw [eq_div_iff hd,Weights.combined]
  push_cast
  rw [← hq,← hb]
  ring

end BoundaryDomains.Discount
