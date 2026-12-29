import Theoretical.Inverse.GraphScore.SpareWeight
import Theoretical.Inverse.GraphScore.BaseWeight
import Theoretical.Inverse.GraphScore.OccurrenceRanks
import Paper.Inverse.Readers.ReaderBlocks

/-! # The precise weighted loss at all the short rows -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem cut_unchanged (j : J) (b : Bill (L j)) (hb : b ≠ wbase (L j)) :
    totalRank (cutW L P X ∘ entry L ⟨j,b⟩) = totalRank (P ∘ entry L ⟨j,b⟩) := by
  rcases b with k|⟨r,q⟩
  · have hk : k ≠ some (.inr (.inr false)) := fun he => hb (congrArg Sum.inl he)
    rw [entry,markAt,Layout.base_score,Layout.base_score,cut_frame L P X j k hk]
  · rw [entry,markAt,cut_block]

theorem cut_rank [Fintype J] (a : J → ℕ) (hr : ∀ j, (X j).rank + a j = (P (Wnode L j)).rank)
    (hf : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) :
    totalRank (cutW L P X ∘ occurrence L) + ∑ j, a j = amount L * d := by
  apply occurrence_local
  intro j b
  have h0 : totalRank (P ∘ entry L ⟨j,b⟩) = d := hf _
  split
  · rename_i he
    subst b
    refine Eq.trans ?_ h0
    rw [entry,wbase,markAt,Layout.base_score,Layout.base_score]
    exact cut_base L P X j (a j) (hr j)
  · rename_i he
    rw [add_zero,cut_unchanged L P X j b he,h0]

end BoundaryDomains.Compiler
