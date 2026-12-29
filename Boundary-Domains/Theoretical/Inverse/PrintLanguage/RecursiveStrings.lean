import Theoretical.Inverse.PrintLanguage.RecursiveRanges
import Statement.Inverse.CounterCode.PhraseData

/-! # Words carrying numerical parameters -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem compute_digits {i j k l : A → ℕ} (hi : Computable i) (hj : Computable j)
    (hk : Computable k) (hl : Computable l) :
    Computable (fun a => digits (i a) (j a) (k a) (l a)) := by
  exact Computable.list_append.comp (Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp
      (.const [Action.clear]) (compute_repeat hi Action.incX)) (compute_repeat hj Action.incY))
    (compute_repeat hk Action.incZ)) (compute_repeat hl Action.halve)

theorem compute_compose {xs : A → List Request} {u : A → ℕ}
    (hx : Computable (fun a => (xs a).flatMap phrase)) (hu : Computable u) :
    Computable (fun a => composeRow (xs a) (u a)) := by
  exact Computable.list_append.comp hx (compute_repeat hu Action.post)

end BoundaryDomains.Counter
