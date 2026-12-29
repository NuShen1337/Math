import Theoretical.Inverse.ThresholdWriter.PaddedList

/-! # The reserved list writes at the original tolerance for every index order -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short
open scoped Classical

variable {V J : Type} {z : ℝ}

theorem ordered_write [Fintype J] [IndexOrder J] (f : J → Expr V) (d : ℕ) (hz : 0 ≤ z) :
    price .complex (shorten (Minimum.reserved f)) d z ≤ price .complex f d z := by
  obtain ⟨X,hx,he⟩ := price_attained .complex f d z
  choose Y hy h using fun j => Minimum.reserved_write f j hx hz
  have hf := joined_feasible hx (together_feasible hy)
  rw [← he]
  refine (price_le _ _ hf).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  rw [short_total _ _ _ hz]
  exact Finset.sum_le_sum (fun j _ => h j)

end BoundaryDomains.CodeGraph
