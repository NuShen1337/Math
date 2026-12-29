import Theoretical.Inverse.ContestWords.CountPairs

/-! # Only active reject pairs contribute to the slot count -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem sum_reject (C : Contest) (k : ℕ) :
    crossesBefore C k = ∑ a : C.game.cross,
      if a.val.2.val+C.labels*a.val.1.val < k then 1 else 0 := by
  let f (a : Fin C.labels × Fin C.labels) :=
    if a.2.val+C.labels*a.1.val < k then 1 else (0:ℕ)
  have he : (univ.filter (fun a => a∈C.game.cross))=C.game.cross := by ext; simp
  unfold crossesBefore
  rw [grid_sum (fun i j => if crosses C i j ∧ j+C.labels*i < k then 1 else 0)]
  calc
    _ = ∑ a, if a∈C.game.cross then f a else 0 := by
      apply sum_congr rfl
      intro a _
      simp only [crosses_fin]
      by_cases h : a ∈ C.game.cross <;> simp [h,f]
    _ = ∑ a ∈ C.game.cross, f a := by rw [← sum_filter,he]
    _ = _ := sum_subtype _ (fun _ => Iff.rfl) _

end BoundaryDomains.Counter
