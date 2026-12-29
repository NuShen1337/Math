import Theoretical.Inverse.PaymentChecks.PrefixBounds
import Theoretical.Inverse.DiscountCode.TermPrefix

/-! # The printed approximation with the smaller common denominator -/

noncomputable section
namespace BoundaryDomains.Discount

open Finset
open scoped Classical

variable {W : Weights} {B : ℕ → Prop} {x : ℝ}

theorem Tracks.prefix_approximation (h : Tracks W B x) (hb : ∀ i, ∃ j ≥ i, B j) (i : ℕ) :
    1 < W.cutDenom i ∧
    W.cutDenom i ≤ 2 * W.base ^ W.time i * (W.time i+1)^(i+1) ∧
    (∃ a : ℤ, (W.prefixSum B (i+1):ℝ) * (W.cutDenom i:ℝ) = a) ∧
    0 < x-(W.prefixSum B (i+1):ℝ) ∧
    x-(W.prefixSum B (i+1):ℝ) ≤ 1/(W.base:ℝ)^W.time (i+1) ∧
    1/(W.base:ℝ)^W.time (i+1) < 1/(W.cutDenom i:ℝ)^(i+1) := by
  have hh : 0 < W.cutDenom i := by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos W.base_pos))
      (prod_pos (fun j _ => W.positive j))
  have hu := (W.denom_floor i).trans (Nat.le_of_dvd hh (W.term_divides (le_refl i)))
  exact ⟨hu,W.cut_upper i,shorter_prefix W B i,sub_pos.mpr (h.strict_tail hb _),
    (h (i+1)).2,one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast W.cut_power i)⟩

end BoundaryDomains.Discount
