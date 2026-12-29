import Statement.Inverse.DiscountCode.BitSeries
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Adding guaranteed payments without changing the oracle degree -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem odd (E : ℕ → Prop) (i : ℕ) : interlace E (2*i+1) ↔ E i := by
  simp [interlace,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]

theorem guaranteed (E : ℕ → Prop) (i : ℕ) : ∃ j ≥ i, interlace E j := by
  exact ⟨2*i,by omega,Or.inl (by omega)⟩

theorem interlace_decides : Computes X (interlace E) ↔ Computes X E := by
  constructor
  · intro h
    have hf : Run X (fun i : ℕ => 2*i+1) := ((Run.const 2).nmul Run.id).succ
    exact (h.comp hf).ext (odd E)
  intro h
  exact ((Run.id.nmod (.const 2)).neqNat (.const 0)).or (h.comp (Run.id.ndiv (.const 2)))

theorem interlace_lists (h : Lists Zero E) : Lists Zero (interlace E) := by
  exact ((Run.id.nmod (.const 2)).neqNat (.const 0)).lists.or
    (h.comp (Run.id.ndiv (.const 2)))

end BoundaryDomains.Discount
