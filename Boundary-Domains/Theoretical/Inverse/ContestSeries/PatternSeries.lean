import Theoretical.Inverse.ContestSeries.LongWeights
import Theoretical.Inverse.DiscountCode.TermBound

/-! # The rational term of the coded series agrees with the paid rank -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem term_payout (hr : W.base=radix k) (ht : W.time=T)
    (hl : W.slots=fun i => (L i).slots) (hb : ∀ i, b i=true ↔ B i) (i : ℕ) :
    (W.term B i:ℝ)=payout (factor k) T (payments L b) i := by
  unfold Weights.term payout payments Contest.reward weightAt
  rw [factor_ratio]
  by_cases h : B i
  · simp only [h,(hb i).mpr h,↓reduceIte,Weights.weight_cast,Weights.denom,
      hr,ht,hl,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [inv_pow]
    simp only [mul_inv_rev,div_eq_mul_inv]
    ring
  have hf : b i≠true := fun e => h ((hb i).mp e)
  simp [h,hf]

end BoundaryDomains.Discount
