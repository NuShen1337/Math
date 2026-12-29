import Statement.Inverse.DiscountCode.NewPriceData
import Theoretical.Inverse.ContestSeries.PatternSeries

/-! # The price formula in the rational discount parameter -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem weight_power (p : ℚ) (i : ℕ) :
    weightAt p i = ((p^2:ℚ):ℝ)^i / 2^(i+1) := by
  rw [weightAt,ratio,Rat.cast_pow,div_pow,div_div,pow_succ (2:ℝ)]

theorem cost_formula (ht : W.time=T) (hl : W.slots=fun i => (L i).slots)
    (hb : ∀ i, b i=true ↔ B i) (p : ℚ) :
    tariff p T (payments L b)=quoted W B (p^2) := by
  have he (i : ℕ) : payout p T (payments L b) i=prize W B (p^2) i := by
    rw [payout,weight_power,payments,Contest.reward,prize,ht,hl]
    by_cases h : B i
    · simp only [h,(hb i).mpr h,↓reduceIte]
      rw [← div_div,mul_one_div]
    have hf : b i≠true := fun e => h ((hb i).mp e)
    simp [h,hf]
  unfold tariff proceeds quoted
  rw [Rat.cast_pow,funext he]

end BoundaryDomains.Discount
