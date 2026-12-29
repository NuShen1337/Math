import Statement.Inverse.DiscountCode.BitReader
import Theoretical.Foundations.Oracle.BoundedSum
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Exact rational weights and requested precisions are computable -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.run_denom (W : Weights) : Run X W.denom := by
  exact ((Run.const 2).nmul ((Run.const W.base).npow W.timeRun.lift)).nmul W.slotRun.lift

theorem Weights.run_weight (W : Weights) : Run X W.weight := by
  exact (Run.const (1:ℚ)).qdiv W.run_denom.toRat

theorem Weights.run_precision (W : Weights) : Run X W.precision := by
  exact (Run.const 8).nmul W.run_denom

theorem Weights.run_sum (W : Weights) (h : Computes X B) : Run X (W.prefixSum B) := by
  have ht : Run X (W.term B) := h.ite W.run_weight (.const 0)
  exact (ht.comp (Run.snd (A:=ℕ))).qsum Run.id

end BoundaryDomains.Discount
