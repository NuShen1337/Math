import Theoretical.Foundations.RefineCuts.IndexedPredicate
import Paper.Foundations.RefineCuts.IndexedSaturation

/-! # Uniform specialization from checker code to a labelled graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Saturation

theorem MNYCompression.checkers (h : MNYCompression) :
    ∃ (F : Samples) (c : ℕ × ℕ → ℕ), Uniform F ∧ Run Zero c ∧ Numbering F c ∧
      (∀ e, Saturated (F.table e).G (F.m e) (sentence e)) ∧
      ∀ e d, 0 < d → optimum .complex (F.table e).G.Adj d 0 < F.m e := by
  exact h.labelled_unattained _ sentence_level

end BoundaryDomains.Effective
