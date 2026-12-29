import Theoretical.Inverse.GraphScore.Reduced
import Theoretical.Inverse.Axes.LayoutSlot
import Theoretical.Inverse.Axes.LayoutOrder

/-! # The first axis of a private frame is never a filler -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem cut_unused (r : Hold (Core L) (Trial L)) (i : Fin 7) :
    cutW L P X ((setup L).layout.atReader r (.inr i)) =
      P ((setup L).layout.atReader r (.inr i)) := by
  rcases r with r|⟨u,a⟩
  · rfl
  · have hn : (privatePair a).place (.inr i) ≠ 0 :=
      (rest_avoids (privatePair a) (Fin.natAdd 2 i)).1
    exact cut_other L P X (some u) _ hn

theorem cut_block (r : Hold (Core L) (Trial L)) (q : Extra) :
    cutW L P X ∘ (setup L).layout.label (.inr (r,q)) =
      P ∘ (setup L).layout.label (.inr (r,q)) := by
  funext v
  rcases v with a|i
  · simp only [Function.comp_apply,Layout.label,Reader.block,Layout.atReader,combine_other]
    exact cut_fresh L P X r (q,a)
  · exact cut_unused L P X r i

theorem cut_frame (j : J) (k : Option (RowTrial (L j)))
    (hk : k ≠ some (.inr (.inr false))) :
    cutW L P X ∘ rail (k.map (trialAt L j)) = P ∘ rail (k.map (trialAt L j)) := by
  funext i
  rcases k with _|u|x|(_|_)
  · rfl
  · rfl
  · rfl
  · exact (hk rfl).elim
  · rfl

end BoundaryDomains.Compiler
