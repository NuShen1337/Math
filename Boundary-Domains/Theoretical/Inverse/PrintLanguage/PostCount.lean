import Theoretical.Inverse.PrintLanguage.RequestPhrase

/-! # Posting a list of payments preserves the tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem count_posts (c : Cursor) (n : ℕ) :
    (scan c (List.replicate n .post)).count=c.count+n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,scan,ih,advance]
    dsimp
    omega

theorem count_requests (c : Cursor) (xs : List Request) :
    (scan c (xs.flatMap phrase)).count=c.count := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,scan_append,ih,count_phrase]

theorem report_requests (c : Cursor) (xs : List Request) :
    report c (xs.flatMap phrase)=xs.flatMap offer := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,report_append,report_phrase,ih]

end BoundaryDomains.Counter
