import Theoretical.Inverse.AlgebraicPrice.DenomGrowth
import Theoretical.Inverse.AlgebraicPrice.TotalDenominator
import Theoretical.Inverse.DiscountCode.TermPrefix
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-! # Liouville approximation of the discounted cost -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Tracks.liouville (h : Tracks W B x) (hb : ∀ i, ∃ j ≥ i, B j) (q : ℚ) :
    Liouville ((q:ℝ)-x) := by
  intro n
  let i := q.den+n
  obtain ⟨a,ha⟩ := translated_prefix W B q i
  refine ⟨a,(W.combined q i:ℤ),by exact_mod_cast W.combined_gt q i,?_,?_⟩
  · rw [Int.cast_natCast,← ha]
    exact (sub_lt_sub_left (h.strict_tail hb _) _).ne
  rw [Int.cast_natCast,← ha,sub_sub_sub_cancel_left,abs_sub_comm,
    abs_of_nonneg (h (i+1)).1]
  exact ((h (i+1)).2).trans_lt (W.limit_lt (by unfold i; omega) (by unfold i; omega))

end BoundaryDomains.Discount
