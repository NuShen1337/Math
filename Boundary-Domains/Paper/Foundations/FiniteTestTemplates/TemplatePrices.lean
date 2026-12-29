import Theoretical.Foundations.FiniteTestTemplates.ShortOutput
import Theoretical.Foundations.FiniteTestTemplates.ShortExtract
import Theoretical.Inverse.Shortening.ShortPrice

/-! # Prices for the replicated fixed stencil -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype V] [Fintype J] (q : J → Clause V)

theorem read_cost (F : Coeff) (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    price F (presentation q) d (factor laws*t) ≤
      price F (stacked q (shorten laws)) d t := by
  obtain ⟨Z,hz,he⟩ := price_attained F (stacked q (shorten laws)) d t
  obtain ⟨X,Y,rfl⟩ := split_blocks Z
  have hx := (available _ _ hz).1
  rw [← he]
  refine (price_le (presentation q) _ (X := X ∘ Sum.inl) (fun _ => hx _)).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (loaded_bound q X Y hx ht)) (by positivity)

theorem limit_cost :
    limiting .complex (presentation q) ≤ limiting .complex (stacked q (shorten laws)) :=
  transport_limit (zero_lt_one.trans_le (factor_one laws)) (read_cost q .complex)

theorem written_cost (h : HasModel .complex (presentation q) d) :
    price .complex (stacked q (shorten laws)) d 0 = 0 := by
  obtain ⟨Z,hz,he⟩ := load_stencil h
  refine le_antisymm ((price_le _ _ hz).trans ?_) (price_nonneg _ _ _ _)
  rw [he,Nat.cast_zero,zero_div]

end BoundaryDomains.Template
