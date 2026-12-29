import Theoretical.Inverse.RealWeights.BitValues
import Theoretical.Inverse.RealWeights.PrefixCuts

/-! # Oracle equivalence for separated uniformly computable real weights -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem weighted_reading (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3)
    (hm : Measures Effective.Zero W) (hc : Reads Effective.Zero c) (B : ℕ → Prop) (X : Oracle) :
    Reads X (c - ∑' i, chosen W B i) ↔ Computes X B := by
  have hc' : Reads X c := Measures.lift hc
  constructor
  · intro h
    have hs : Reads X (c - (c - ∑' i, chosen W B i)) := Measures.sub hc' h
    rw [sub_sub_cancel] at hs
    exact reads_bits hw hp ht hm.lift hs
  intro h
  exact Measures.sub hc' (bits_read hw hp ht hm.lift h)

end BoundaryDomains.Digit
