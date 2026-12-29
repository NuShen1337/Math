import Theoretical.Inverse.DiscountCode.NextPayment
import Theoretical.Inverse.DiscountCode.Distinguish

/-! # The comparison algorithm reconstructs its own prefix -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {a : ℕ → ℚ}

theorem Tracks.recover (h : Tracks W B x) (hr : Run X a)
    (ha : ∀ k, |(a k:ℝ)-x| ≤ (1/2:ℝ)^k) : Run X (W.prefixSum B) := by
  refine Run.id.loop (T:=fun _ : ℕ => W.prefixSum B)
    (step:=fun z => W.update a z.2.1 z.2.2) ?_
    (W.run_step hr Run.snd.left Run.snd.right) (fun _ i => h.advance ha i)
  exact Run.const _

end BoundaryDomains.Discount
