import Theoretical.Foundations.FiniteDecision.RowIdentity
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # Thresholds and limits are independent of the numbering -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Effective

theorem numbered_scores {p : Inversion} {r : Rows p} {H : SimpleGraph (GlobalGraph r)}
    (e : GlobalGraph r ≃ Fin n)
    (hs : ∀ d, 0 < d →
      ((Fintype.card (GlobalGraph r):ℝ) / 11 ≤ optimum .complex H.Adj d 0 ↔
        Solvable p.clause ∧ 11 ∣ d) ∧
      ((Fintype.card (GlobalGraph r):ℝ) / 11 ≤ optimum .real H.Adj d 0 ↔
        Solvable p.clause ∧ 22 ∣ d))
    (hl : ¬Solvable p.clause →
      soft .complex H.Adj < (Fintype.card (GlobalGraph r):ℝ) / 11) :
    hardScores p (label H e) := by
  have he := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [he] at hs hl
  refine ⟨fun d hd => ?_,?_⟩
  · rw [label_optimum,label_optimum]
    exact hs d hd
  · rw [label_soft]
    exact hl

theorem ratio_iff {p : Inversion} {T : Graph} (hs : hardScores p T) (real : Bool) :
    reachesRatio real T ↔ yesInversion p := by
  cases real
  · simpa [reachesRatio,field] using (hs.1 11 (by decide)).1
  · simpa [reachesRatio,field] using (hs.1 22 (by decide)).2

end BoundaryDomains.FiniteTest
