import Theoretical.Foundations.RetainedCode.PrintedRows
import Theoretical.Foundations.RetainedCode.CompactPrinting

/-! # The exceptional two-vertex graph uses two singleton parts -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.listed_numbering (H : Games) : Numbering H.listed H.listedLabel := by
  intro e
  by_cases hs : H.survive e
  · simpa only [Games.listed,Games.listedLabel,hs,↓reduceIte] using H.kept_rows e hs
  · simp only [Games.listed,Games.listedLabel,hs,↓reduceIte]
    exact ⟨fun _ hi => hi,fun a ha => ⟨a,ha,rfl⟩,fun _ _ _ _ hn he => (hn he).elim⟩

end BoundaryDomains.Effective
