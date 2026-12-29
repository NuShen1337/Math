import Mathlib.Data.Rat.Encodable
import Mathlib.Computability.Partrec

/-! # An executable search for the strictly bracketed rational coordinate -/

namespace BoundaryDomains.Clock.Lift

open Encodable

def candidate (n : ℕ) : ℚ := (Encodable.decode n).getD 0

def accepts (p q : ℕ) (a b y : ℚ) (n : ℕ) : Bool :=
  let r := candidate n
  decide (0 < r ∧ r < 1 ∧ a*r^q < y ∧ y < a*r^q+b*r^(2*p))

def select (p q : ℕ) (a b y : ℚ)
    (h : y = 1 ∨ ∃ n, accepts p q a b y n = true) : ℚ × ℚ :=
  if he : y = 1 then (1,1) else
    let r := candidate (Nat.find (h.resolve_left he))
    (r,(y-a*r^q)/(b*r^(2*p)))

end BoundaryDomains.Clock.Lift
