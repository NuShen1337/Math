import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # A binary input word and a stack of unary counters -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

structure Tape where
  word : List Bool
  stack : List ℕ

def Tape.mass (s : Tape) := s.word.length + s.stack.length + s.stack.sum

def Tape.atSlot (s : Tape) (j : ℕ) := s.stack[j]?.getD 0

def Tape.atBit (s : Tape) (j : ℕ) := s.word[j]?.getD false

def Tape.push (s : Tape) (j : ℕ) : Tape := ⟨s.word,j :: s.stack⟩

def initial (w : List Bool) : Tape := ⟨w,[]⟩

/-- All registers hold unary integers. Reading a bit or a width does not
provide the inverse operation of constructing an exponentially large integer. -/
inductive Op where
  | add | sub | mul | quot | rem | same | lt | bit | width

def Op.apply (x y : ℕ) : Op → ℕ
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .quot => x/y
  | .rem => x%y
  | .same => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .bit => (x.testBit y).toNat
  | .width => x.size

end BoundaryDomains.Bounded
