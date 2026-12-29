import Theoretical.Inverse.PrintLanguage.DigitWords

/-! # Effective shift, square and edge words -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem compute_shifts {u : A → ℕ} (hu : Computable u) :
    Computable (fun a => spell (shifts (u a))) := by
  refine spell_range (v:=fun _ i => Request.shift (i+1))
    (Primrec.nat_sub.to_comp.comp hu (.const 1)) ?_
  exact Computable.list_append.comp (compute_digits
    (Primrec.nat_add.to_comp.comp Computable.snd (.const 1)) (.const 0) (.const 0)
    (.const 0)) (.const [Action.shift])

theorem compute_squares {u : A → ℕ} (hu : Computable u) :
    Computable (fun a => spell (squares (u a))) := by
  refine spell_range (v:=fun _ => Request.square) hu ?_
  exact Computable.list_append.comp (compute_digits Computable.snd
    (.const 0) (.const 0) (.const 0)) (.const [Action.square])

theorem compute_edge {i j : A → ℕ} (hi : Computable i) (hj : Computable j) :
    Computable (fun a => phrase (.edge (i a) (j a))) := by
  exact Computable.list_append.comp (compute_digits hi hj (.const 0) (.const 0))
    (.const [Action.edge])

end BoundaryDomains.Counter
