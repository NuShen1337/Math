import Theoretical.Inverse.DiscountCode.OracleWeights

/-! # Oracle computation of one prefix update -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {a : ℕ → ℚ} {A : Type} [Alphabet A] {f : A → ℕ} {g : A → ℚ}

theorem Weights.read_next (W : Weights) (ha : Run X a) (hf : Run X f) (hg : Run X g) :
    Computes X (fun u => W.accepts a (f u) (g u)) := by
  exact (hg.qadd ((W.run_weight.comp hf).qdiv (.const 2))).qlt
    (ha.comp (W.run_precision.comp hf))

theorem Weights.run_step (W : Weights) (ha : Run X a) (hf : Run X f) (hg : Run X g) :
    Run X (fun u => W.update a (f u) (g u)) := by
  exact hg.qadd ((W.read_next ha hf hg).ite (W.run_weight.comp hf) (.const 0))

end BoundaryDomains.Discount
