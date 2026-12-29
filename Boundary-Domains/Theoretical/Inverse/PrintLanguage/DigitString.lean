import Theoretical.Inverse.PrintLanguage.SilentDigits
import Statement.Inverse.CounterCode.PhraseData

/-! # Loading the four numerical fields does not issue a test -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem scan_digits (c : Cursor) (i j k h : ℕ) :
    scan c (digits i j k h)=⟨i,j,k,h,c.sample,c.count⟩ := by
  simp only [digits,scan_append,scan,advance,move_x,move_y,move_z,move_h,zero_add]

theorem report_digits (c : Cursor) (i j k h : ℕ) :
    report c (digits i j k h)=[] := by
  unfold digits
  rw [report_append,report_append,report_append,report_append]
  rw [silent _ .incX _ (fun _ => rfl),silent _ .incY _ (fun _ => rfl),
    silent _ .incZ _ (fun _ => rfl),silent _ .halve _ (fun _ => rfl)]
  rfl

end BoundaryDomains.Counter
