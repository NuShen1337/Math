import Theoretical.Inverse.PrintLanguage.PostCount
import Theoretical.Inverse.PrintLanguage.ReadSpelling

/-! # Correctness of the printed list of tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem report_all (c : Cursor) (xs : List Request) (n : ℕ) (x : Request) :
    x ∈ report c (composeRow xs n) ↔ x ∈ xs ∧ x≠.skip := by
  rw [composeRow,report_append,report_requests,silent _ .post _ (fun _ => rfl),
    List.append_nil,List.mem_flatMap]
  simp only [mem_offer]
  simp

theorem encodes_all (xs : List Request) (n : ℕ) {P : Request → Prop}
    (h : ∀ x, P x ↔ x∈xs ∧ x≠.skip) : encodes (composeRow xs n) n P := by
  refine ⟨?_,fun x => (h x).trans (report_all _ _ _ _).symm⟩
  rw [composeRow,scan_append,count_posts,count_requests]
  exact zero_add n

end BoundaryDomains.Counter
