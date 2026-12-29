import Theoretical.Inverse.DiscountCode.TermBound
import Theoretical.Foundations.Oracle.FiniteSimulation
import Theoretical.Foundations.Oracle.BoolSearch

/-! # Finite witnesses for an increasing approximation of the payment stream -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {f : ℕ → ℕ}

theorem stage_le (W : Weights) (hf : ∀ i, B i ↔ Halt (f i)) (n t : ℕ) :
    W.prefixSum (fun i => seen (f i) t) n ≤ W.prefixSum B n := by
  apply sum_le_sum
  intro i _
  by_cases hs : seen (f i) t
  · have hb := (hf i).mpr (seen_halt hs)
    simp [Weights.term,hs,hb]
  rw [term_no W (B:=fun j => seen (f j) t) hs]
  exact term_nonneg W _ _

theorem exact_stage (W : Weights) (hf : ∀ i, B i ↔ Halt (f i)) (n : ℕ) :
    ∃ t, W.prefixSum (fun i => seen (f i) t) n=W.prefixSum B n := by
  have hh (i : ℕ) (_ : i<n) : ∃ j, B i → seen (f i) j := by
    by_cases he : B i
    · obtain ⟨t,ht⟩ := halt_seen ((hf i).mp he)
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => (he h).elim⟩
  obtain ⟨t,ht⟩ := bounded_stages hh
  refine ⟨t,sum_congr rfl ?_⟩
  intro i hi
  obtain ⟨s,hst,hs⟩ := ht i (mem_range.mp hi)
  have he : seen (f i) t ↔ B i :=
    ⟨fun h => (hf i).mpr (seen_halt h),fun h => seen_mono (hs h) hst⟩
  simp only [Weights.term,he]

end BoundaryDomains.Discount
