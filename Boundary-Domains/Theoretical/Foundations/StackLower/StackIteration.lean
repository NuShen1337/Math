import Statement.Foundations.StackLower.StackState

/-! # Composition at an exact number of TM2 transitions -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

variable {x y z : L.State}

theorem Layout.after_one (h : TM2.step L.code x = some y) : L.after 1 x = some y := by
  exact h

theorem Layout.after_add (h : L.after k x = some y) (g : L.after l y = some z) :
    L.after (k+l) x = some z := by
  unfold Layout.after at *
  rw [Nat.add_comm k l,Function.iterate_add_apply,h,g]

theorem Layout.after_two (h : TM2.step L.code x = some y) (g : L.after k y = some z) :
    L.after (1+k) x = some z := by
  exact Layout.after_add (Layout.after_one h) g

end BoundaryDomains.Bounded.Stack
