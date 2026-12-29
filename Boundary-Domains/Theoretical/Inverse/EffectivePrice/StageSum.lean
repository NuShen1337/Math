import Theoretical.Inverse.EffectivePrice.FiniteStage
import Theoretical.Inverse.DiscountCode.OracleWeights

/-! # Computing finite-stage prices as rational numbers -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {f : ℕ → ℕ}

theorem stage_sum (W : Weights) (hf : Run Zero f) :
    Run Zero (fun z : ℕ × ℕ => W.prefixSum (fun i => seen (f i) z.2) z.1) := by
  have hs : Computes Zero (fun z : (ℕ × ℕ) × ℕ => seen (f z.2) z.1.2) :=
    sees (hf.comp Run.snd) Run.fst.right
  have ht : Run Zero (fun z : (ℕ × ℕ) × ℕ => W.term (fun i => seen (f i) z.1.2) z.2) :=
    hs.ite (W.run_weight.comp Run.snd) (.const 0)
  exact ht.qsum Run.fst

end BoundaryDomains.Discount
