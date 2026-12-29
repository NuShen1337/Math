import Theoretical.Inverse.ThresholdWriter.PaddedBuild
import Theoretical.Inverse.Programs.ProgramPrice

/-! # Identical costs before shortening and a same-window upper bound afterwards -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Short

theorem reserve_price [Fintype J] (L : J → Expr V) (d : ℕ) (z : ℝ) :
    price .complex (reserved L) d z = price .complex L d z := by
  simp only [price,charges,numerator,reserved,reserve_value]

theorem same_window [Fintype J] (L : J → Expr V) (d : ℕ) (hz : 0 ≤ z) :
    price .complex (shorten (reserved L)) d z ≤ price .complex L d z := by
  obtain ⟨T,ht,he⟩ := price_attained .complex L d z
  obtain ⟨U,hu,h⟩ := reserved_extension L ht hz
  rw [← he]
  exact (price_le _ _ hu).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

end BoundaryDomains.Minimum
