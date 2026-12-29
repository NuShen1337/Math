import Theoretical.Inverse.PrintLanguage.DigitString

/-! # The stack of labels is built in reverse order -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem scan_label (c : Cursor) (i : ℕ) :
    scan c (takeLabel i)=⟨i,0,0,0,i :: c.sample,c.count⟩ := by
  rw [takeLabel,scan_append,scan_digits]
  rfl

theorem report_label (c : Cursor) (i : ℕ) : report c (takeLabel i)=[] := by
  rw [takeLabel,report_append,report_digits]
  rfl

theorem scan_labels (c : Cursor) (xs : List ℕ) :
    (scan c (xs.flatMap takeLabel)).sample=xs.reverse++c.sample ∧
    (scan c (xs.flatMap takeLabel)).count=c.count := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,scan_append,scan_label,(ih _).1,(ih _).2]
    simp

theorem report_labels (c : Cursor) (xs : List ℕ) :
    report c (xs.flatMap takeLabel)=[] := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,report_append,report_label,ih]
    rfl

end BoundaryDomains.Counter
