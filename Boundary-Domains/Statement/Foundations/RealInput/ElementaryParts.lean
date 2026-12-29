import Statement.Foundations.RealInput.BinaryDecision

/-! # Unsigned terms for a signed rational expression -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

/-- The three entries encode (positive part minus negative part) / denominator. -/
abbrev RatioParts (α : Type) := α × α × α

def plusParts {α : Type} (add mul : α → α → α) (u v : RatioParts α) : RatioParts α :=
  (add (mul u.1 v.2.2) (mul v.1 u.2.2),add (mul u.2.1 v.2.2) (mul v.2.1 u.2.2),
    mul u.2.2 v.2.2)

def timesParts {α : Type} (add mul : α → α → α) (u v : RatioParts α) : RatioParts α :=
  (add (mul u.1 v.1) (mul u.2.1 v.2.1),add (mul u.1 v.2.1) (mul u.2.1 v.1),
    mul u.2.2 v.2.2)

def ones : ℕ → Arithmetic
  | 0 => .rational 0
  | n+1 => .addition (ones n) (.rational 1)

def parts : ℕ → RatioParts Arithmetic
  | 0 => (.rational 0,.rational 0,.rational 1)
  | n+1 =>
    let u := n.unpair.2
    if n.unpair.1 = 0 then (.variableName (keyCode (read u)),.rational 0,.rational 1)
    else if n.unpair.1 = 1 then
      (ones u.unpair.1,ones u.unpair.2.unpair.1,ones (u.unpair.2.unpair.2+1))
    else if n.unpair.1 = 2 then
      plusParts Arithmetic.addition Arithmetic.product (parts u.unpair.1) (parts u.unpair.2)
    else timesParts Arithmetic.addition Arithmetic.product (parts u.unpair.1) (parts u.unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

def represents (p : Arithmetic) (u : RatioParts Arithmetic) : Prop :=
  elementary u.1 ∧ elementary u.2.1 ∧ elementary u.2.2 ∧
    ∀ v, 0 < u.2.2.eval v ∧ p.eval v * u.2.2.eval v = u.1.eval v - u.2.1.eval v

def sumWord (u v : Bits) := [true,false] ++ u ++ v

def mulWord (u v : Bits) := [true,true] ++ u ++ v

def partsWord (n : ℕ) : RatioParts Bits :=
  (text (parts n).1,text (parts n).2.1,text (parts n).2.2)

def partsRow (n : ℕ) (tab : List (RatioParts Bits)) : RatioParts Bits :=
  let m := n-1
  let t := m.unpair.1
  let u := m.unpair.2
  let l := tab.getD u.unpair.1 ([],[],[])
  let r := tab.getD u.unpair.2 ([],[],[])
  if n = 0 then partsWord 0
  else if t = 0 then
    ([false,false] ++ fieldCode (keyCode (read u)),text (.rational 0),text (.rational 1))
  else if t = 1 then (text (ones u.unpair.1),text (ones u.unpair.2.unpair.1),
    text (ones (u.unpair.2.unpair.2+1)))
  else if t = 2 then plusParts sumWord mulWord l r
  else timesParts sumWord mulWord l r

end BoundaryDomains.RealInput
