import Theoretical.Inverse.DiscountCode.TermPrefix
import Statement.Inverse.DiscountCode.BitReader

/-! # The comparison is robust to the prescribed oracle error -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {a : ℕ → ℚ}

theorem Tracks.decode (h : Tracks W B x) (ha : ∀ k, |(a k:ℝ)-x| ≤ (1/2:ℝ)^k) (i : ℕ) :
    W.accepts a i (W.prefixSum B i) ↔ B i := by
  have ht := abs_le.mp ((ha _).trans (W.error i))
  have hp : 0 < (W.weight i:ℝ) := by exact_mod_cast W.weight_pos i
  unfold Weights.accepts
  rw [← Rat.cast_lt (K:=ℝ),Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  constructor
  · intro he
    by_contra hn
    linarith [h.absent hn]
  intro he
  linarith [h.present he]

theorem Tracks.advance (h : Tracks W B x) (ha : ∀ k, |(a k:ℝ)-x| ≤ (1/2:ℝ)^k) (i : ℕ) :
    W.prefixSum B (i+1)=W.update a i (W.prefixSum B i) := by
  simp only [prefix_add,Weights.update,h.decode ha,Weights.term]

end BoundaryDomains.Discount
