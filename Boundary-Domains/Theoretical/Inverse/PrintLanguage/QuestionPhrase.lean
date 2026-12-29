import Theoretical.Inverse.PrintLanguage.PushLabels

/-! # The list seen at the question instruction -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem sample_data (c : Cursor) (xs : List ℕ) :
    (scan c (samples xs)).sample=xs ∧ (scan c (samples xs)).count=c.count := by
  rw [samples,scan_append,(scan_labels _ _).1,(scan_labels _ _).2]
  simp [scan,advance]

theorem sample_silent (c : Cursor) (xs : List ℕ) : report c (samples xs)=[] := by
  rw [samples,report_append,report_labels]
  rfl

end BoundaryDomains.Counter
