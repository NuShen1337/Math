import Theoretical.Inverse.PrintLanguage.QuestionPhrase

/-! # Every test has one numerical interpretation -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem report_phrase (c : Cursor) (x : Request) : report c (phrase x)=offer x := by
  cases x with
  | skip => rfl
  | question xs =>
    rw [phrase,report_append,sample_silent,report,see,(sample_data _ _).1]
    simp [report]
  | _ =>
    simp only [phrase,report_append,report_digits,scan_digits,report,see,List.nil_append,
      List.append_nil]

theorem count_phrase (c : Cursor) (x : Request) : (scan c (phrase x)).count=c.count := by
  cases x with
  | skip => rfl
  | question xs =>
    rw [phrase,scan_append]
    exact (sample_data _ _).2
  | _ => simp only [phrase,scan_append,scan_digits,scan,advance]

end BoundaryDomains.Counter
