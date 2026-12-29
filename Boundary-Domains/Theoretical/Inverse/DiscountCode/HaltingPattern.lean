import Theoretical.Inverse.DiscountCode.InterlaceBits
import Theoretical.Foundations.Oracle.SearchMachine

/-! # An effective sequence of indices for the interlaced set -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem halting_pattern (h : Lists Zero E) :
    ∃ f : ℕ → ℕ, Run Zero f ∧ ∀ i, interlace E i ↔ Halt (f i) := by
  obtain ⟨c,hc⟩ := list_code (interlace_lists h)
  exact ⟨fun i => Nat.pair c i,(Run.const c).npair Run.id,hc⟩

end BoundaryDomains.Discount
